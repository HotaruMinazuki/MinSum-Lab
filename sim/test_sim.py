"""Run from MinSum-Lab with python -B -m unittest -v sim.test_sim."""
import itertools
import random
import unittest
from fractions import Fraction as F

from . import (
    AdaptiveBinary, AllMature, Binary, Decay, FullMerge, GreedyDual, KV,
    MatureRent, NeverMerge, PooledRent, SearchLimit, brute, compact_cost,
    cover_dp, frames, global_instance, interval_optimum, newest_optimum, opt_cost,
    optimum, ratio, run, score, verify_dual, verify_kv_reads,
)
from .exact import _all_states


class Accounting(unittest.TestCase):
    def test_empty_and_zero(self):
        self.assertEqual(run([None, (), []], AdaptiveBinary()).cost, 0)
        a = run([None, 0, (0, 0)], AdaptiveBinary())
        self.assertEqual(a.covers, ((), (1,), (7,)))
        self.assertEqual((a.build, a.read, a.cost), (0, 2, 2))
        self.assertEqual(run([0, 0], GreedyDual(2)).cost, 0)
        self.assertEqual(ratio(0, 0), 1)
        with self.assertRaises(ZeroDivisionError):
            ratio(1, 0)

    def test_only_final_cover_billed(self):
        a = run([1, 1], AdaptiveBinary())
        self.assertEqual((a.build, a.read, a.cost, a.builds), (3, 2, 5, 2))
        b = score([(2, 3), None, None], [(1, 3), (3,), (1, 2)])
        self.assertEqual((b.build, b.read), (12, 5))

    def test_exact_numbers(self):
        seq = ["1/3", F(1, 7), 2 ** 5000]
        expected = optimum(seq).cost
        self.assertEqual(cover_dp(seq).cost, expected)
        self.assertEqual(interval_optimum(seq).cost, expected)
        self.assertEqual(brute(seq).cost, expected)
        self.assertEqual(opt_cost(["1/3"]), F(4, 3))
        self.assertEqual(compact_cost([0], [10 ** 24]), 10 ** 24)

    def test_invalid_inputs(self):
        for x in [0.1, -1, True, "nan"]:
            with self.assertRaises(ValueError):
                run([x], AdaptiveBinary())
        with self.assertRaises(ValueError):
            KV("x", 2, 1, 3)
        with self.assertRaises(ValueError):
            Decay(1, ((2, 2),))
        for c in [(), ((),), ((1, 1),), ((2,),), ((1,), ())]:
            with self.assertRaises(ValueError):
                score([1], c)
        with self.assertRaises(ValueError):
            run([1], GreedyDual(1), k=2)
        with self.assertRaises(ValueError):
            score([1, 1], [(1,), (1, 2)], k=1)
        with self.assertRaises(ValueError):
            opt_cost([KV("x", 2)])
        with self.assertRaises(SearchLimit):
            cover_dp([1] * 5)
        with self.assertRaises(SearchLimit):
            brute([1, 1, 1], limit=1)
        with self.assertRaises(SearchLimit):
            interval_optimum([3, 3, 3], limit=1)

    def test_causal_read(self):
        history = []
        def sequence():
            for t in range(1, 7):
                history.append(t)
                yield t
        class Observer(NeverMerge):
            def step(self, t, batch, cover, weight):
                if history != list(range(1, t + 1)):
                    raise AssertionError("lookahead")
                return super().step(t, batch, cover, weight)
        run(sequence(), Observer())

    def test_prefix_independence(self):
        p = [None, 3, (1, 2), 0, None, 2]
        for alg in (Binary, AdaptiveBinary, FullMerge, NeverMerge, PooledRent,
                    AllMature, MatureRent, lambda: GreedyDual(2)):
            long = run(p + [10 ** 8, None, 7], alg()).covers
            for i in range(len(p) + 1):
                self.assertEqual(run(p[:i], alg()).covers, long[:i])

    def test_no_fictitious_rebuild(self):
        a = run([20] + [None] * 1000, AdaptiveBinary())
        self.assertEqual((a.build, a.read, a.builds), (20, 1001, 1))

    def test_ab_exact_tick(self):
        # t=4 singleton batch too heavy: merge the two old components only.
        seq = [3, 3, None, 100]
        self.assertEqual(run(seq, AdaptiveBinary()).covers[-1], (4, 3))
        self.assertEqual(run([3, 3, None, None], AdaptiveBinary()).covers[-1], (3,))
        self.assertEqual(run([3, 3, None, None], Binary()).covers[-1], (3,))
        for n in range(1, 100):
            self.assertEqual(run([1] * n, AdaptiveBinary()).covers, run([1] * n, Binary()).covers)

    def test_greedy_dual_ties_and_drops(self):
        self.assertEqual(run([1, 1, 1], GreedyDual(2)).covers[-1], (7,))
        self.assertEqual(run([3, 1, 2], GreedyDual(2)).covers[-1], (1, 6))
        xs = [Decay(10, ((3, 0),)), 9, 2]
        self.assertEqual(run(xs, GreedyDual(2)).covers[-1], (7,))

    def test_dual(self):
        valid = verify_dual([2, 1], [[3], [0, 2]])
        self.assertTrue(valid.feasible)
        self.assertEqual(valid.value, 5)
        fail = verify_dual([2, 1], [[3], [2, 2]])
        self.assertFalse(fail.feasible)
        self.assertEqual((fail.interval, fail.offending_mask, fail.max_violation), ((1, 2), 1, 1))


class Extended(unittest.TestCase):
    def test_expiring_newest_counterexample(self):
        for xs in ([KV("x", 10, 3), KV("y", 10), KV("z", 1)],
                   [Decay(10, ((3, 0),)), 10, 1]):
            for k, general, strict in [(None, 26, 27), (2, 21, 31)]:
                self.assertEqual(newest_optimum(xs, k).cost, strict)
                for oracle in (brute, cover_dp, interval_optimum, optimum):
                    self.assertEqual(oracle(xs, k).cost, general)
        # Positive integer marker with a subsequent read.
        xs = [KV("x", 10, 3, 1), KV("y", 10), KV("z", 1), None]
        self.assertEqual(cover_dp(xs).cost, 29)
        self.assertEqual(newest_optimum(xs).cost, 30)

    def test_idle_decrease(self):
        xs = [Decay(10, ((3, 0),)), Decay(10, ((3, 0),)), None, None]
        self.assertEqual(cover_dp(xs, no_idle=True).cost, 27)
        self.assertEqual(cover_dp(xs).cost, 25)
        self.assertEqual(interval_optimum(xs).cost, 25)

    def test_explicit_tombstone_and_own_expiry(self):
        x = [KV(1, 99, value="old"), KV(1, 15, expires=3, tombstone=2, value="new"),
             None, KV.delete(1, 1), KV(1, 9, value="alive")]
        f = list(frames(x))
        self.assertEqual(f[2].weight(3), 2)
        self.assertEqual(f[2].weight(1), 99)
        self.assertEqual(f[2].global_weight(1), 0)
        self.assertEqual(f[3].weight(15 & f[3].universe), 1)
        for policy in (AdaptiveBinary(), NeverMerge(), GreedyDual(2)):
            answer = run(x, policy, lift=True)
            self.assertEqual(verify_kv_reads(x, answer.covers), len(x))

    def test_freezing_and_rebirth(self):
        x = [KV("k", 9), KV("k", 2), None, None]
        # Old 1 stays frozen across overwrite. A later rebirth of 1 maps to ∅.
        covers = [(1,), (1, 2), (2, 3), (1, 2)]
        z = score(x, covers, lift=True)
        self.assertEqual(z.covers, ((1,), (1, 3), (3,), (3,)))
        self.assertEqual((z.read, z.build), (5, 11))
        self.assertLessEqual(z.cost, score(global_instance(x), covers).cost)
        self.assertEqual(verify_kv_reads(x, z.covers), len(x))

    def test_collision_and_drop(self):
        xs = [(KV("k", 30), KV("k", 8), KV("z", 5))]
        z = score(xs, [(1, 2, 3, 4)], lift=True)
        self.assertEqual(z.covers, ((3, 4),))
        self.assertEqual((z.build, z.read), (13, 2))
        self.assertEqual(verify_kv_reads(xs, z.covers), 2)

    def test_unrestricted_cover_count(self):
        self.assertEqual([len(_all_states(u)) for u in (0, 1, 3, 7, 15)],
                         [1, 1, 5, 109, 32297])

    def test_exhaust_small(self):
        for xs in itertools.product((None, 0, 1, 5), repeat=3):
            for k in (None, 1, 2):
                c = opt_cost(xs, k)
                self.assertEqual(c, brute(xs, k).cost)
                self.assertEqual(c, cover_dp(xs, k).cost)
                self.assertEqual(c, interval_optimum(xs, k).cost)

    def test_tree_monge(self):
        rng = random.Random(9827183)
        for _ in range(150):
            n = rng.randrange(1, 23)
            w = [rng.choice([0, 1, 4, 8, F(1, 10), 10**12]) for _ in range(n)]
            q = [rng.choice([1, 3, 100]) for _ in range(n)]
            self.assertEqual(compact_cost(w, q), compact_cost(w, q, fast=False))

    def test_full_dp_four_records(self):
        xs = [KV("x", 4, 3, 1), KV("y", 10), (KV("z", 0), KV("z", 2))]
        for k in (None, 2):
            self.assertEqual(cover_dp(xs, k).cost, interval_optimum(xs, k).cost)

    def test_weight_switches(self):
        rng = random.Random(5815)
        for _ in range(120):
            xs = [KV(rng.randrange(2), rng.randrange(6), rng.randrange(t, 6))
                  for t in range(1, 4)]
            xs.insert(rng.randrange(4), None)
            for k in (None, 1, 2):
                true = cover_dp(xs, k)
                self.assertEqual(true.cost, cover_dp(global_instance(xs), k).cost)
                sol = interval_optimum(xs, k)
                self.assertEqual(sol.cost, true.cost)
                self.assertEqual(verify_kv_reads(xs, sol.covers), verify_kv_reads(xs, true.covers))
                if k:
                    self.assertLessEqual(run(xs, GreedyDual(k)).cost, k * true.cost)


if __name__ == "__main__":
    unittest.main()
