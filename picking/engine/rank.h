// Experimental selector for one fresh DB, one CF, one serial writer.
// Included only in the generated LevelCompactionBuilder translation unit.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <map>
#include <mutex>
#include <set>
#include <vector>

#include "payload.h"

namespace ROCKSDB_NAMESPACE {
namespace pick_lab {
struct LabState {
  std::mutex mutex;
  int policy = 0;
  int planned = -1;  // Only the separate clairvoyant control reads this.
  size_t slots = 0;
  uint64_t eligible = 0, rejected = 0, changed = 0;
  Payload payload;
  std::map<uint64_t, long double> progress;
};

inline LabState& State() {
  static LabState state;
  return state;
}

void Configure(int policy, size_t capacity, const std::vector<int>& counts) {
  auto& s = State();
  std::lock_guard<std::mutex> guard(s.mutex);
  s.policy = policy;
  s.slots = capacity;
  s.eligible = s.rejected = s.changed = 0;
  s.progress.clear();
  s.payload.Setup(counts, capacity);
}

void Observe(int x, int plan) {
  auto& s = State();
  std::lock_guard<std::mutex> guard(s.mutex);
  s.planned = plan;
  if (s.policy >= 4 && s.policy <= 8) s.payload.Observe(x, s.policy);
}

void Report(uint64_t& eligible, uint64_t& rejected, uint64_t& changed) {
  auto& s = State();
  std::lock_guard<std::mutex> guard(s.mutex);
  eligible = s.eligible;
  rejected = s.rejected;
  changed = s.changed;
}

struct Entry {
  uint64_t number;
  long double written, bottom, score, price, t, z;
};

inline void Rank(VersionStorageInfo* info, const std::vector<int>& order,
                 std::vector<int>* out) {
  auto& s = State();
  std::lock_guard<std::mutex> guard(s.mutex);
  if (!s.policy) return;
  const auto& inputs = info->LevelFiles(1);
  const auto* cmp = info->InternalComparator()->user_comparator();
  auto reject = [&]() {
    ++s.rejected;
    s.progress.clear();
  };
  if (order.size() != inputs.size() || inputs.size() != s.slots + 1 ||
      s.slots == 0)
    return reject();

  std::set<uint64_t> seen;
  std::vector<Entry> records;
  std::vector<FileMetaData*> overlaps;
  for (auto* f : inputs) {
    if (f->being_compacted || f->marked_for_compaction ||
        f->compensated_file_size != f->fd.GetFileSize())
      return reject();
    overlaps.clear();
    info->GetOverlappingInputs(2, &f->smallest, &f->largest, &overlaps);
    if (overlaps.size() != 1) return reject();
    auto* base = overlaps.front();
    if (base->being_compacted || base->marked_for_compaction ||
        cmp->Compare(base->smallest.user_key(), f->smallest.user_key()) > 0 ||
        cmp->Compare(base->largest.user_key(), f->largest.user_key()) < 0 ||
        !seen.insert(base->fd.GetNumber()).second)
      return reject();
    const long double a = f->fd.GetFileSize();
    const long double b = base->fd.GetFileSize();
    if (!(b > a && a > 0)) return reject();
    const auto id = f->fd.GetNumber();
    const auto it = s.progress.find(id);
    const auto credit = it == s.progress.end() ? 0.L : it->second;
    records.push_back(
        {id, a, b, b / a, b - a, 2 * a / (b - a), std::min(credit, b - a)});
  }
  ++s.eligible;
  int pick = order.front();
  if (s.policy >= 4) {
    std::map<int, int> indexes;
    std::set<int> observed;
    for (size_t j = 0; j < inputs.size(); ++j) {
      auto label = inputs[j]->smallest.user_key().ToString().substr(0, 4);
      if (label.size() != 4 ||
          label.find_first_not_of("0123456789") != std::string::npos)
        return reject();
      int band = std::stoi(label);
      observed.insert(band);
      indexes.emplace(band, static_cast<int>(j));
    }
    int chosen =
        s.policy == 9 ? s.planned : s.payload.Select(observed, s.policy);
    if (!indexes.count(chosen)) return reject();
    pick = indexes[chosen];
  } else if (s.policy == 1) {
    // RefinedMOR, Wei et al., Algorithm 1. Ratios are not bucketized here.
    long double lo = std::numeric_limits<long double>::infinity();
    for (const auto& x : records) lo = std::min(lo, x.score);
    long double best = std::numeric_limits<long double>::infinity();
    for (size_t j = 0; j < records.size(); ++j) {
      long double q = records[j].score;
      if (q < 1.05L * lo) {
        if (j + 1 == records.size()) {
          pick = static_cast<int>(j);
          break;
        }
        q = 0.05L * q - records[j + 1].score;
      }
      if (q < best) {
        best = q;
        pick = static_cast<int>(j);
      }
    }
  } else {
    // The optional biased experiment advances MOR's preferred candidate twice
    // as fast. Progress follows physical SST numbers, so an L0 rewrite resets
    // it.
    const int n = static_cast<int>(records.size());
    long double sum = 0;
    int largest = 0;
    for (int i = 0; i < n; ++i) {
      sum += records[i].t;
      if (records[i].t > records[largest].t) largest = i;
    }
    auto speed = [&](int i) {
      return s.policy == 3 && i == order.front() ? 2.L : 1.L;
    };
    if ((n - 1) * records[largest].t >= 1 + sum) {
      pick = largest;
    } else {
      long double step = std::numeric_limits<long double>::infinity();
      for (int i = 0; i < n; ++i) {
        const long double limit = (records[i].price - records[i].z) / speed(i);
        if (limit < step) {
          step = limit;
          pick = i;
        }
      }
      for (int i = 0; i < n; ++i) {
        auto& x = records[i];
        x.z = std::min(x.price, x.z + step * speed(i));
      }
    }
    s.progress.clear();
    for (int i = 0; i < n; ++i) {
      if (i != pick) s.progress.emplace(records[i].number, records[i].z);
    }
  }
  if (pick != order.front()) {
    ++s.changed;
    *out = order;
    auto chosen = std::find(out->begin(), out->end(), pick);
    if (chosen == out->end()) {
      out->clear();
      return reject();
    }
    std::rotate(out->begin(), chosen, chosen + 1);
  }
}
}  // namespace pick_lab
}  // namespace ROCKSDB_NAMESPACE
