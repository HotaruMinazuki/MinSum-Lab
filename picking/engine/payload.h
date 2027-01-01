// Payload rules for the serial, fixed-width experiment only.
// All scalar cost counters count logical records, not SST bytes.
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

  void Forecast(int x) {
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
      held.erase(drop);
      if (r == 1) cursor = drop + 1;
    }
  }

  int Adapt() const {
    const auto best = std::min_element(cost.begin(), cost.end());
    const auto& leader = states[best - cost.begin()];
    std::vector<int> proposal(present.begin(), present.end());
    std::sort(proposal.begin(), proposal.end(), [&](int i, int j) {
      return std::make_tuple(leader.count(i), b[i], i) <
             std::make_tuple(leader.count(j), b[j], j);
    });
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
    for (int& n : b) n -= 4;
    last.resize(b.size());
  }

  void Observe(int x, int policy) {
    if (policy == 5) Forecast(x);
    paid += 8 + (present.count(x) ? 0 : b[x]);
    present.insert(x);
    progress[x] = 0;
  }

  int Select(const Bands& actual, int policy) {
    if (actual != present || actual.size() != k + 1) return -1;
    const int pick = policy == 4 ? Guard() : Adapt();
    present.erase(pick);
    progress.erase(pick);
    return pick;
  }
};
}  // namespace pick_lab
}  // namespace ROCKSDB_NAMESPACE
