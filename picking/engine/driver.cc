// A fresh, serial experiment. Do not link the experimental ranker into other
// DBs.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <exception>
#include <filesystem>
#include <iostream>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "rocksdb/db.h"
#include "rocksdb/metadata.h"
#include "rocksdb/options.h"
#include "rocksdb/statistics.h"

#ifdef EXPERIMENTAL_PICKER
namespace ROCKSDB_NAMESPACE {
namespace pick_lab {
void Configure(int, size_t, const std::vector<int>&);
void Observe(int, int);
void Report(uint64_t&, uint64_t&, uint64_t&);
}  // namespace pick_lab
}  // namespace ROCKSDB_NAMESPACE
#endif

using namespace ROCKSDB_NAMESPACE;
namespace {
using Clock = std::chrono::steady_clock;
using DBPtr = std::unique_ptr<DB>;
using Numbers = std::vector<int>;
void Require(bool ok, const std::string& msg) {
  if (!ok) throw std::runtime_error(msg);
}
void Check(const Status& status) { Require(status.ok(), status.ToString()); }
std::string Key(int band, int offset) {
  char s[42];
  std::snprintf(s, sizeof s, "%04d/%06d", band, offset);
  return s;
}
std::string Value(int band, int offset, int tick) {
  char s[64];
  std::snprintf(s, sizeof s, "%04d/%06d/%08d", band, offset, tick);
  std::string result(s);
  result.resize(1024, '.');
  return result;
}
Numbers Parse(const std::string& src) {
  std::istringstream in(src);
  Numbers result;
  for (std::string token; std::getline(in, token, ',');)
    result.push_back(std::stoi(token));
  return result;
}
template <typename Range>
void Print(const Range& values) {
  bool comma = false;
  std::cout << "[";
  for (const auto& v : values) {
    if (comma) std::cout << ',';
    std::cout << v;
    comma = true;
  }
  std::cout << "]";
}

Options Settings(uint64_t budget, bool rr) {
  Options op;
  op.create_if_missing = true;
  op.paranoid_checks = true;
  op.num_levels = 3;
  op.write_buffer_size = 4 << 20;
  op.level0_file_num_compaction_trigger = 1;
  op.level_compaction_dynamic_level_bytes = false;
  op.target_file_size_base = 2 << 20;
  op.max_bytes_for_level_base = budget;
  op.compression = kNoCompression;
  op.compaction_pri = rr ? kRoundRobin : kMinOverlappingRatio;
  op.ttl = 0;
  op.periodic_compaction_seconds = 0;
  op.max_background_jobs = 2;
  op.max_subcompactions = 1;
  op.statistics = CreateDBStatistics();
  return op;
}

void Wait(DB* db) {
  WaitForCompactOptions opt;
  opt.timeout = std::chrono::seconds(45);
  Check(db->WaitForCompact(opt));
}

void Update(DB* db, int band, int n, int tick) {
  for (int j = 0; j < n; ++j) {
    Check(db->Put(WriteOptions(), Key(band, j), Value(band, j, tick)));
  }
  FlushOptions f;
  f.wait = true;
  Check(db->Flush(f));
  Wait(db);
}

void Verify(DB* db, const Numbers& sizes, const Numbers& last, int width) {
  std::unique_ptr<Iterator> it(db->NewIterator(ReadOptions()));
  it->SeekToFirst();
  for (size_t i = 0; i < sizes.size(); ++i) {
    for (int j = 0; j < sizes[i]; ++j) {
      const std::string key = Key(static_cast<int>(i), j);
      const auto expected =
          Value(static_cast<int>(i), j, j < width ? last[i] : 0);
      Require(it->Valid() && it->key().ToString() == key &&
                  it->value().ToString() == expected,
              "scan mismatch " + key);
      std::string actual;
      Check(db->Get(ReadOptions(), key, &actual));
      Require(actual == expected, "read mismatch " + key);
      it->Next();
    }
  }
  Check(it->status());
  Require(!it->Valid(), "unaccounted keys");
}

struct Layout {
  std::set<int> active;
  std::vector<uint64_t> bottom;
  uint64_t high = 0, total = 0, smallest = UINT64_MAX, largest = 0;
};

Layout Inspect(DB* db, const Numbers& sizes, int width) {
  std::vector<LiveFileMetaData> files;
  db->GetLiveFilesMetaData(&files);
  Layout state;
  state.bottom.resize(sizes.size());
  for (const auto& f : files) {
    int band = std::stoi(f.smallestkey.substr(0, 4));
    Require(band >= 0 && static_cast<size_t>(band) < sizes.size(), "bad band");
    Require(f.smallestkey == Key(band, 0), "non-aligned left boundary");
    state.total += f.size;
    if (f.level == 1) {
      Require(state.active.insert(band).second, "L1 duplicate");
      Require(f.largestkey == Key(band, width - 1), "non-aligned L1 end");
      state.high += f.size;
      state.smallest = std::min<uint64_t>(state.smallest, f.size);
      state.largest = std::max<uint64_t>(state.largest, f.size);
    } else {
      Require(f.level == 2 && state.bottom[band] == 0, "non-L2 or duplicate");
      Require(f.largestkey == Key(band, sizes[band] - 1), "non-aligned L2 end");
      state.bottom[band] = f.size;
    }
  }
  for (auto x : state.bottom) Require(x > 0, "missing L2");
  return state;
}

void Close(DBPtr& db) {
  Check(db->Close());
  db.reset();
}

void Trial(const std::string& dir, const std::string& mode, size_t k,
           const Numbers& sizes, const Numbers& trace, bool meter,
           const Numbers& plan) {
  Require(!std::filesystem::exists(dir), "refusing an existing database path");
  const int width = 4;
  Require(k > 0 && k < sizes.size() && sizes.size() <= 1000 && !trace.empty(),
          "bad configuration");
  for (int n : sizes) Require(n >= 16 && n <= 1200, "invalid base size");
  for (int i : trace)
    Require(i >= 0 && static_cast<size_t>(i) < sizes.size(), "bad request");
  int policy = mode == "refined"  ? 1
               : mode == "clock"  ? 2
               : mode == "bias"   ? 3
               : mode == "guard"  ? 4
               : mode == "adapt"  ? 5
               : mode == "meter"  ? 6
               : mode == "tight"  ? 7
               : mode == "steady" ? 8
               : mode == "oracle" ? 9
                                  : 0;
  Require(policy == 9 ? (meter && plan.size() == trace.size()) : plan.empty(),
          "invalid oracle input");
  if (policy >= 6) {
    for (int n : sizes) Require(n >= 40 && n <= 256, "unsupported band width");
    Require(trace.size() <= 1000000, "outside experimental counter range");
  }
  Require(policy != 0 || mode == "mor" || mode == "rr", "unknown policy");
#ifndef EXPERIMENTAL_PICKER
  Require(policy == 0, "stock binary");
#endif
  DBPtr db;
  Numbers last(sizes.size());
  uint64_t initial = 0;
  {
    auto config = Settings(8200, false);
    config.error_if_exists = true;
    Check(DB::Open(config, dir, &db));
    for (size_t i = 0; i < sizes.size(); ++i) {
      Update(db.get(), static_cast<int>(i), sizes[i], 0);
    }
    Require(Inspect(db.get(), sizes, width).active.empty(), "initial L1");
    Verify(db.get(), sizes, last, width);
    initial = config.statistics->getTickerCount(FLUSH_WRITE_BYTES) +
              config.statistics->getTickerCount(COMPACT_WRITE_BYTES);
    Close(db);
  }
  const uint64_t budget = 5240 * k + 2600;
  auto config = Settings(budget, mode == "rr");
  config.create_if_missing = false;
#ifdef EXPERIMENTAL_PICKER
  pick_lab::Configure(policy, k, sizes);
#endif
  Check(DB::Open(config, dir, &db));
  auto stat = [&](uint32_t id) {
    return config.statistics->getTickerCount(id);
  };
  uint64_t upper_min = UINT64_MAX, upper_max = 0;
  int64_t bottom_min = INT64_MAX, bottom_max = INT64_MIN;
  auto record_files = [&](const Layout& layout) {
    upper_min = std::min(upper_min, layout.smallest);
    upper_max = std::max(upper_max, layout.largest);
    for (size_t i = 0; i < sizes.size(); ++i) {
      const int64_t delta =
          static_cast<int64_t>(layout.bottom[i]) - 1048LL * sizes[i];
      bottom_min = std::min(bottom_min, delta);
      bottom_max = std::max(bottom_max, delta);
    }
  };
  if (meter) record_files(Inspect(db.get(), sizes, width));
  auto before = stat(COMPACT_WRITE_BYTES);
  const auto f0 = stat(FLUSH_WRITE_BYTES), read0 = stat(COMPACT_READ_BYTES);
  const auto w0 = stat(WAL_FILE_BYTES), stall0 = stat(STALL_MICROS);
  std::set<int> pending;
  Numbers victims;
  std::vector<uint64_t> latency, flush_steps, compact_steps, drain_steps;
  auto last_f = f0, last_c = before;
  auto measure = [&]() {
    auto f = stat(FLUSH_WRITE_BYTES), c = stat(COMPACT_WRITE_BYTES);
    Require(f >= last_f && c >= last_c, "counters decreased");
    flush_steps.push_back(f - last_f);
    compact_steps.push_back(c - last_c);
    last_f = f;
    last_c = c;
  };
  uint64_t max_live = 0, max_l1 = 0, forced = 0;
  int tick = 0;
  for (int x : trace) {
    last[x] = ++tick;
    auto start = Clock::now();
#ifdef EXPERIMENTAL_PICKER
    if (policy >= 4) pick_lab::Observe(x, policy == 9 ? plan[tick - 1] : -1);
#endif
    Update(db.get(), x, width, tick);
    latency.push_back(std::chrono::duration_cast<std::chrono::nanoseconds>(
                          Clock::now() - start)
                          .count());
    if (meter) measure();
    pending.insert(x);
    auto state = Inspect(db.get(), sizes, width);
    if (meter) record_files(state);
    max_live = std::max(max_live, state.total);
    max_l1 = std::max(max_l1, state.high);
    int drop = -1;
    if (pending.size() > k) {
      ++forced;
      for (int b : pending)
        if (!state.active.count(b)) drop = b;
      Require(drop >= 0, "no down-compaction at required trigger");
      pending.erase(drop);
    }
    Require(pending == state.active,
            "unexpected L1 pick or different threshold");
    if (policy == 9)
      Require(drop == plan[tick - 1], "clairvoyant selection mismatch");
    victims.push_back(drop);
  }
  const auto midway = stat(COMPACT_WRITE_BYTES);
  Verify(db.get(), sizes, last, width);
  for (int x : pending) {
    std::string lo = Key(x, 0), hi = Key(x, 999999);
    Slice a(lo), b(hi);
    CompactRangeOptions opt;
    opt.bottommost_level_compaction = BottommostLevelCompaction::kSkip;
    Check(db->CompactRange(opt, &a, &b));
    Wait(db.get());
    if (meter) {
      const auto c = stat(COMPACT_WRITE_BYTES);
      Require(c >= last_c && stat(FLUSH_WRITE_BYTES) == last_f,
              "unexpected flush or decrease at drain");
      drain_steps.push_back(c - last_c);
      last_c = c;
    }
  }
  const auto end = stat(COMPACT_WRITE_BYTES);
  const auto settled = Inspect(db.get(), sizes, width);
  if (meter) record_files(settled);
  Require(settled.active.empty(), "drain left pending files");
  Verify(db.get(), sizes, last, width);
  uint64_t eligible = 0, rejected = 0, changed = 0;
#ifdef EXPERIMENTAL_PICKER
  pick_lab::Report(eligible, rejected, changed);
#endif
  if (policy && (eligible != forced || rejected)) {
    throw std::runtime_error(
        "selector mismatch, eligible=" + std::to_string(eligible) +
        ", rejected=" + std::to_string(rejected) +
        ", forced=" + std::to_string(forced));
  }
  const auto flush = stat(FLUSH_WRITE_BYTES) - f0;
  const auto wal = stat(WAL_FILE_BYTES) - w0;
  const auto reads = stat(COMPACT_READ_BYTES) - read0;
  const auto stalls = stat(STALL_MICROS) - stall0;
  Close(db);
  Check(DB::Open(config, dir, &db));
  Require(Inspect(db.get(), sizes, width).active.empty(), "reopen debt");
  Verify(db.get(), sizes, last, width);
  Close(db);
  std::cout << "{\"policy\":\"" << mode << "\",\"picks\":";
  Print(victims);
  std::cout << ",\"terminal\":";
  Print(pending);
  std::cout << ",\"bottom\":";
  Print(settled.bottom);
  if (meter) {
    std::cout << ",\"steps_flush\":";
    Print(flush_steps);
    std::cout << ",\"steps_compact\":";
    Print(compact_steps);
    std::cout << ",\"steps_drain\":";
    Print(drain_steps);
    std::cout << ",\"live_bounds\":[" << upper_min << ',' << upper_max << ','
              << bottom_min << ',' << bottom_max << ']';
  }
  std::cout << ",\"build\":" << initial << ",\"flush\":" << flush
            << ",\"compaction\":" << midway - before
            << ",\"drain\":" << end - midway << ",\"compaction_read\":" << reads
            << ",\"wal\":" << wal << ",\"stall_us\":" << stalls
            << ",\"max_live\":" << max_live << ",\"max_l1\":" << max_l1
            << ",\"eligible\":" << eligible << ",\"rejected\":" << rejected
            << ",\"changed\":" << changed << ",\"elapsed_ns\":";
  Print(latency);
  std::cout << "}\n";
}
}  // namespace
int main(int argc, char** argv) {
  try {
    Require(argc == 6 ||
                ((argc == 7 || argc == 8) && std::string(argv[6]) == "--meter"),
            "usage: binary NEW_DB_DIRECTORY POLICY SLOTS SIZES_CSV TRACE_CSV "
            "[--meter [ORACLE_CSV]]");
    Trial(argv[1], argv[2], std::stoul(argv[3]), Parse(argv[4]), Parse(argv[5]),
          argc >= 7, argc == 8 ? Parse(argv[7]) : Numbers());
    return 0;
  } catch (const std::exception& e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
