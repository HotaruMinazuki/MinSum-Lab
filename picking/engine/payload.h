// Payload rules for the serial, fixed-width experiment only.
// The adviser counts logical records. Policies 6-8 also maintain two
// separate worst-endpoint SST byte counters to certify a proposal.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <deque>
#include <limits>
#include <map>
#include <set>
#include <tuple>
#include <vector>

namespace ROCKSDB_NAMESPACE {
namespace pick_lab {
class Payload {
  using Bands = std::set<int>;
  std::vector<int> b;
  std::vector<uint64_t> last;
  std::array<Bands, 4> states;
  std::array<uint64_t, 4> cost{};
  std::deque<int> history;
  std::map<int, long double> progress;
  Bands present;
  size_t k = 0;
  uint64_t paid = 0, tick = 0;
  int cursor = 0;
  // Signed arithmetic. Driver limits this trial to a million requests.
  int64_t paid_upper = 0, base_lower = 0;
  int maximum = 0;
  int64_t Low(int j) const { return 1048LL * (b[j] + 4) + 1300; }
  int64_t High(int j) const { return Low(j) + 150; }

  void Forecast(int x, bool meter) {
    if (meter) {
      paid_upper += 5680 + 5540 * present.count(x);
      base_lower += 5650 + 5510 * states[0].count(x);
    }
    last[x] = ++tick;
    if (history.size() == 16) history.pop_front();
    history.push_back(x);
    for (size_t r = 0; r < states.size(); ++r) {
      auto& held = states[r];
      cost[r] += 8 + (held.count(x) ? 0 : b[x]);
      held.insert(x);
      if (held.size() <= k) continue;
      auto score = [&](int j) -> uint64_t {
        if (r == 0) return b[j];
        if (r == 1) return (j + static_cast<int>(b.size()) - cursor) % b.size();
        if (r == 2) {
          return b[j] * (1 + std::count(history.begin(), history.end(), j));
        }
        return last[j];
      };
      const int drop =
          *std::min_element(held.begin(), held.end(), [&](int i, int j) {
            return std::make_tuple(score(i), b[i], i) <
                   std::make_tuple(score(j), b[j], j);
          });
      if (meter && r == 0) base_lower += Low(drop);
      held.erase(drop);
      if (r == 1) cursor = drop + 1;
    }
  }

  int Adapt(int policy) {
    const auto best = std::min_element(cost.begin(), cost.end());
    const auto& leader = (policy == 8 && cost[0] - *best < 5ULL * maximum)
                             ? states[0]
                             : states[best - cost.begin()];
    std::vector<int> proposal(present.begin(), present.end());
    std::sort(proposal.begin(), proposal.end(), [&](int i, int j) {
      return std::make_tuple(leader.count(i), b[i], i) <
             std::make_tuple(leader.count(j), b[j], j);
    });
    if (policy >= 6) {
      // Before dropping one label the candidate set has k+1 members.
      // Charge the full upper price on labels absent from the reference.
      // Dropping one such label transfers its fee into paid_upper. Dropping
      // a shared label instead earns credit for the new reference-only label.
      const int64_t num = policy == 7 ? 101 : 105;
      const int64_t v = num * (5650 + 5510) - 100 * 5680;
      int64_t bill = 100 * paid_upper;
      for (int i : present)
        if (!states[0].count(i)) bill += 100 * High(i);
      for (int i : states[0])
        if (!present.count(i)) bill -= v;
      for (int i : proposal) {
        int64_t extra = states[0].count(i) ? 100 * High(i) - v : 0;
        if (bill + extra <= num * base_lower) {
          paid_upper += High(i);
          return i;
        }
      }
      return -1;
    }
    uint64_t reserve = paid;
    for (int q : states[0])
      if (!present.count(q)) reserve += b[q];
    for (int v : proposal) {
      uint64_t amount = reserve + (states[0].count(v) ? b[v] : 0);
      if (8 * amount <= 9 * cost[0]) return v;
    }
    return -1;
  }

  int Guard() {
    // Eq. (3) in GUARD.md. Independent exact replay checks every tie.
    int j = *std::min_element(
        present.begin(), present.end(),
        [&](int i, int r) { return std::tie(b[i], i) < std::tie(b[r], r); });
    const long double largest = 8.L / b[j];
    long double sum_w = 0;
    for (int v : present) sum_w += 1 + 8.L / b[v];
    if (k * (1 + largest) >= sum_w) return j;
    const long double alpha = std::max(0.L, 1 - sum_w / (9 * k));
    auto speed = [&](int v) {
      return (1 - alpha) / sum_w + (v == j ? alpha / (1 + largest) : 0);
    };
    int pick = -1;
    long double step = std::numeric_limits<long double>::infinity();
    for (int v : present) {
      auto delta = (b[v] - progress[v]) / speed(v);
      if (delta < step - 1.e-12L) {
        step = delta;
        pick = v;
      }
    }
    for (int v : present) {
      progress[v] = std::min<long double>(b[v], progress[v] + step * speed(v));
    }
    return pick;
  }

 public:
  void Setup(const std::vector<int>& counts, size_t cap) {
    *this = Payload();
    k = cap;
    b = counts;
    maximum = *std::max_element(b.begin(), b.end());
    for (int& n : b) n -= 4;
    last.resize(b.size());
  }

  void Observe(int x, int policy) {
    if (policy >= 5) Forecast(x, policy >= 6);
    paid += 8 + (present.count(x) ? 0 : b[x]);
    present.insert(x);
    progress[x] = 0;
  }

  int Select(const Bands& actual, int policy) {
    if (actual != present || actual.size() != k + 1) return -1;
    const int pick = policy == 4 ? Guard() : Adapt(policy);
    present.erase(pick);
    progress.erase(pick);
    return pick;
  }
};
}  // namespace pick_lab
}  // namespace ROCKSDB_NAMESPACE
