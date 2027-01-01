# MinSum-Lab

**[HotaruMinazuki](https://github.com/HotaruMinazuki)** · [Research snapshot v2.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v2.0.0) · [First verified snapshot v1.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v1.0.0) · [Attribution and rights](NOTICE.md) · [CITATION.cff](CITATION.cff)

[中文](README.md) · [Model and proof](research/BALANCE.md) · [Lean build](formal/README.md) · [Reproduction](REPRODUCING.md) · [Benchmarks](evaluation/RESULTS.md) · [Milestones](research/PROGRESS.md)

**PROVED in Lean 4.19.0.** For the unrestricted fixed-weight Min-Sum Dynamization problem of [Mathieu, Rajaraman, Young and Yousefi](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=4), this repository gives a deterministic online algorithm with cost at most **3 OPT** on every finite prefix. It starts empty and has no additive term. This addresses the constant-competitiveness question in [Section 5.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23). Optimal constants and priority remain unsettled. The work has not undergone external peer review.

[RocksDB file picking](picking/README.md) is a separate question. The stable-range model gives an exact deterministic guarantee, an exact randomized value for a single conflict set, and a flow-based offline solver for equal-size slots. In eight controlled, fully drained RocksDB traces the online rule wrote fewer bytes than the default in four, tied in two and wrote more in two. In a separate [experiment with the automatic picker](picking/engine/README.md), an adaptive rule reduced aggregate SST write bytes by 14.68% across 20 held-out synthetic traces. It increased writes on six of them. A [byte-budget filter](picking/engine/BYTES.md) reduced total writes by 18.97% on 24 new inputs, with two regressions. The 5% prefix guarantee depends on the fee ranges and legal actions. A separate run executed a clairvoyant plan in the engine. No universal speedup is claimed.

## Scope

At step $t$ an arbitrary finite batch of fresh IDs arrives. Maintain a family of immutable subsets whose union is exactly the set of IDs seen so far. Pay the weight of every newly displayed set relative to the preceding family, plus one per displayed set. The offline comparator can split, overlap, retain redundant copies, build multiple sets at once, and rebuild on empty batches. The input may have zero weights and arbitrarily long read-only tails.

| Mode | Deterministic upper bound | Entry points |
|---|---:|---|
| Nonnegative fixed real weights | 3 | [Measured.deterministic_fixed](real/MeterExact.lean) and [Pieces.fixed_three](real/MeterStream.lean) |
| Exact rational weights, one observation at birth | 3 | [FractionThree.stream](real/FractionThree.lean) |
| Nonincreasing prices and LSM, including current-head comparators | $82/25=3.28$ | [Accounting for a retained file at expiry](scheduling/sidepay.md), [integer price samples](scheduling/check_measured_sidepay.py), [exact offline costs for long test cases](scheduling/scan_opt.md) |
| Earlier relay algorithm for nonincreasing prices and LSM | $(5+\sqrt5)/2$ | [Hand proof](scheduling/relay.md), [finite-precision extension](scheduling/measured_relay.md) and [exact audit](scheduling/check_relay.py) |
| Nonincreasing weights or the paper's LSM cost | $2+\sqrt3$ | [Measured.deterministic](real/MeterExact.lean) and [Pieces.effective](real/MeterStream.lean) |
| Comparator need only cover current heads, including deletion markers | $2+\sqrt3$ | [Pieces.live_real](real/MeterDisk.lean) |
| Cold probes with ceiling rounding and an optional one-block minimum | 4 with probes and outputs, 7 including scans | [Packing.billed](real/BatchDisk.lean) |
| Any integer tariff $z\le b(z)\le z+1$ | 5 without scans, $(11+\sqrt{17})/2$ with scans, using different settings | [Proof](research/FILE_COUNT.md) |

The mode is selected before execution. In the last row a file with payload $z$ costs an integer between $z$ and $z+1$ to write, and each visible file costs one probe per query. The algorithm pays for selected old inputs at their original block counts. The comparator gets input reads for free. These charges exclude routing, cache effects, WAL, CPU and temporary space.

The [deterministic General algorithm](decline/general/RESTORE.md) has ratio below $8.720086$. It takes a full table of subadditive prices that never increase for an existing set. Under the paper’s additional R2 condition, the same guarantee needs only $O(m\log(m+1))$ exact interval queries for $m$ nonempty batches and no queries on empty steps. [Absolute error up to $2^{-17}$](decline/general/RESTORE.md) is also allowed. See the hand proof and [exact rational audit with `--restore`](decline/general/check_carry.py). A separate [reduction to suffix deletions](decline/general/STACK_TAGS.md) puts the optimal General ratio within a factor of four of an LSM class with one fresh key per nonempty batch and at most one deletion per key. It applies separately to deterministic and oblivious-input randomized ratios.

## Open questions in the original paper

The [nine-question index](research/SECTION_51.md) distinguishes six written answers developed here from the earlier [SciDis result](research/LITERATURE.md) on sublinear randomization. Two questions remain partially answered, on best constants for LSM and General and on bounded batch weights across **both** objectives.

[The first question has a negative answer](research/SHORT_LOWER.en.md). A grouped distribution with $\log m=O(k^7\log k)$ forces a ratio of at least $\ln k+\ln\ln k-o(1)$ on some fixed input, even for randomized algorithms told the length in advance. The arrivals are singletons of positive integer weight at most $m^3+1$. This rules out $O(\min\{k,\log^*m\})$.

For build cost under a hard cap, [resource augmentation](research/AUGMENTATION.md) gives a deterministic $4(k+1)/(k-h+1)$ against every $h\le k$. A [memoryless randomized policy](research/MEMORYLESS.md) has expected ratio $k$ using only the unordered cover and the new weighted batch. With a fixed bound on the ratio of positive batch weights, [the randomized upper bound](research/BOUNDED_RATIO.md) and [the unit expansion lower bound](research/EQUAL_POSITIVE.md) give an optimal randomized ratio of $\ln k+\ln\ln k+o(1)$ and an exact deterministic optimum of $k$. Nonempty zero-weight batches are allowed. The [exact randomized optimum](research/LARGE_SPREAD.md) is $d_k$ for every fixed finite $W$ and all sufficiently large $k$. This includes $k\ge128, W\le1024$ and the [exponential range](research/EXPONENTIAL_SPREAD.md) $k\ge4096, W\le e^{k/512}$. For sufficiently large $k$, this extends to [$W\le(\ln k)^{bk}$ for every fixed $b>0$](research/MULTILEVEL.md), and even to [a growing $b=\ln\ln\ln k-64$](research/GROWING_SPREAD.md). The same optimum holds for [pairwise separated positive batch weights](research/SEPARATION_LINEAR.md) with no bound on their overall spread. Here $d_1=1$ and $d_{j+1}=d_j/(1-e^{-d_j})$. If all nonempty batches have positive weight, the deterministic bound is $2W$ for weight spread $W$. These are written proofs with exact finite audits. Some lemmas have [Lean proofs](formal/README.md). The hard cap applies to published covers, and the randomized claims assume fixed inputs.

For Min-Sum with equal positive batch weights, [at most five insertions](research/EQUAL_WAIT.md) force deterministic ratio at least $17/11$. This is exact if the adversary must wait for a full component after two nonempty arrivals since the last such component. With arbitrary weights the same game has value $1+1/\sqrt2$. See [weight spread](research/SPREAD.md) and [equivalent input classes for LSM and General](research/NORMAL_FORMS.md). [Allowing a third batch per round](research/THREE_EQUAL.md) strictly increases the equal-weight value to the root $R=1.648101285\ldots$ of $117R^4-334R^3+179R^2+174R-141=0$. The lower bound uses at most nine insertions and also holds without any arrival restriction. For arbitrary weights, the [three-arrival value](scheduling/three_prices.md) is exactly $1+\alpha\approx1.753269722$, where $9\alpha^4+14\alpha^3+6\alpha^2-11\alpha-4=0$ and $0.75326<\alpha<0.75327$. [Four arrivals](scheduling/burst_lower.md) force a ratio above 1.7754. For one, two or three arrivals per round, [every finite positive weight spread](research/FINITE_SPREAD.md) strictly lowers the optimum. The policy need never be told the spread. With equal positive weights [a fourth arrival per round](research/EQUAL_BURSTS.md) strictly raises the optimum. At most twelve equally weighted records force a ratio above 1.6503 with up to six arrivals per round. With four, five or six arrivals per round, the [equal-weight upper bounds](research/EQUAL_TREE.md) are 1.75, 1.76 and 1.775 respectively. Each beats the unrestricted-weight lower bound for four arrivals per round.

For Min-Sum with full scans and overlap depth at most $d$ on key ranges, [the tight order of the loss](research/RANGE_DEPTH.md) against unrestricted covers is the least $r$ with $\binom{d+r}d>m$. This includes algorithms that can change their partition at every step.

## Incremental construction

With one query per step and positive integral batch weights at most $B$, a [staged merger](research/INCREMENTAL.md) achieves a total ratio of 49 including source reads and partial work. Its worst per-step traffic is $O(B(1+\log_{B+1}m))$. Any constant-competitive strategy has a matching order lower bound on some inputs. The prefix may stop halfway through a merge. A separate [versioned construction](research/BUCKETS.md) supports updates and tombstones with a resident key directory and row addressing. Its phased variant has a ratio of 69, linear space and order-optimal worst transfer volume for single-row updates. For growing batches the versioned case still has a gap.

The full arguments are written proofs. [Selected components](formal/README.md) have Lean proofs, including the deadline test and a discrete lower bound. The implementations meter payload movements and file probes. CPU and durable metadata I/O are outside these guarantees.

## Proof idea

Schedule a service slot for each unit of internal weight. A merge must preserve a pending reservation. A new ticket for the same unit can only be issued after its previous service. Assign tickets injectively to construction or reading positions in the offline files' lifetimes. Unserved tickets can use birth positions. This bounds total issuance even against overlapping covers. Separate potentials pay for total cost and for construction alone. A reserve from the first nonempty query absorbs all rounding errors.

For decreasing prices, scale the internal price by $a$. If $B,R$ are the comparator's write and read costs, the two accounts imply

$$
B_A+R_A\le(3+a)B+(1+2/a)R.
$$

The coefficients agree at $a=\sqrt3-1$. At fixed prices a final potential cancels the birth charge. The general implementation uses repeated finite approximations to current prices. The integer scheduler never needs a comparison of two arbitrary real numbers. See the [construction](research/BALANCE.md) and [finite-precision controller](formal/TrimDevice.lean).

**OPEN.** The best deterministic factor for fixed prices lies in $(1.7754,3]$. The [fixed-price lower bound](scheduling/burst_lower.md) also applies to LSM and General. For these two models, [one zero-cost overwrite per key](scheduling/carry_lower.md) suffices to force a deterministic ratio strictly above $1.79214$ with at most 421 nonempty batches. A separate [six-weight construction](scheduling/branch_lower.md) raises the lower bound above 1.7925 with a ratio below 6.31 between the largest and smallest batch weights. It can use more batches. A [restricted game](scheduling/gate_lower.md) has exact value 1.792511658875336… while [keeping older keys across several waits](scheduling/persistent.md) forces a deterministic ratio above 1.7925188 for unrestricted LSM. [Splitting the opening batch into single insertions](scheduling/prelude.md) raises the LSM lower bound above 1.80409. Adding a joint discount across keys in General raises its lower bound above 1.809832. A [variant of the General construction](scheduling/discount_static.md) keeps the price of each existing set constant. See the [two-arrival result](scheduling/two_arrivals.md) and the [randomized lower bound](scheduling/frontier_lower.md). Every randomized algorithm has a fixed finite input with at most 32,769 positive insertions on which its expected cost exceeds $1.2647$ times the offline optimum. Shorter certificates force a ratio above $1.263$ with at most 1,025 insertions and [above $1.255$ with at most 321](scheduling/hazard_lower.md). This bound also applies to LSM and General. [Restricted merge bounds](bounds/README.md) depend on the exact rules for empty batches.

## Page transfers and offline comparison

The [synchronous Go experiment](paged/README.md) reads and writes 4 KiB pages. An [exact solver](research/OWNERS.md) partitions responsibility for current keys while allowing overlapping immutable files. A separate [lower bound](research/LAYOUT.md) gives a worst-case expected ratio of at least $b/56$ for a family with $b$ four-word slots per page. It allows free cache hits and an offline dictionary that pays to rearrange values in future query order. [File tests](layout/README.md) count both sort passes. This result does not apply to restricted buffered trees.

## Separate result for a hard limit of k components

**Hand proof, after v1.0.0.** With additive weights, build cost alone and an oblivious input, the optimal randomized ratio for two components is $e/(e-1)$. The [three-component optimum](research/THREE_SLOTS.md) is $d_3=d_2/(1-\exp(-d_2))\approx1.99133141637$, also for singleton arrivals of weights 0 and 1. The [four-component optimum](research/FOUR_SLOTS.md) is $d_4\approx2.30615247270$ and the [five-component optimum](research/FIVE_SLOTS.md) is $d_5\approx2.56137817749$. The [six-component proof](research/SIX_SLOTS.md) bounds growth costs by piecewise linear functions and obtains $d_6\approx2.77565386561$. For [seven components](research/SEVEN_SLOTS.md), charging individual rewrites and checking a finite set of inequalities gives $d_7\approx2.96009350865$. These hold for both arbitrary and equal positive batch masses when nonempty zero-mass batches are allowed. The [lower bound](research/K_LOWER.md) applies to arbitrary online covers, including overlapping copies. It grows as $\ln k+\ln\ln k+o(1)$. A [mass ceiling for each recursive call](research/HARD_BUDGET.md) gives $\ln k+(1+o(1))\ln k/\ln\ln k$ for arbitrary fixed weights. The optimal randomized ratio is therefore $(1+o(1))\ln k$. The next term remains open. A [separate bound](research/K_UPPER.md) is strictly below $k$ for all $k\ge2$. The proof builds on the [SciDis manuscript](https://github.com/OleSpjeldnas/scidis-discoveries/blob/8c189fd0b65ea12c058050cc675c7ad297bac36b/discoveries/randomized-k-component-dynamization-k-over-log-k/paper.md). It separates mandatory writes from rewrites, replaces epoch resets with fractional progress, and uses rational updates. The parent promises to merge at geometric thresholds. Each child gets a strict mass ceiling from the known prefix. The ceilings bound growth costs in terms of [batch entropy](research/HARD_ENTROPY.md), which offline write counts control. [Exact shift integration](sim/check_hard_budget.py) checks finite instances. These results have no end-to-end Lean proof.

[The sharp offline savings bound](research/SPARE_SLOT.md) shows that increasing the capacity from $d$ to $d+1$ saves at least a fraction $1/(\binom{d+1}{2}-1+(35-\sqrt5)/20)$ of optimal rewrite cost. This excludes the first write of each batch.

## Check the archive

Use Python 3.11+ in a full clone. Omit the history flag for a ZIP download.

~~~sh
python -B verify.py --history
~~~

To rerun the proof, install Lean 4.19.0 and the [pinned mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) with its dependencies in the sibling directory mathlib419. See [setup commands](formal/README.md).

~~~sh
python -B formal/check.py --all-local --replay --jobs 3 --threshold 1200 --measured 1200 --heads 500 --mathlib ../mathlib419 --random 1800 --lsm 1200 --dyadic 1600 --output checked.json
python -B verify.py --history --fresh checked.json
~~~

The [archived run](formal/full.json) covers 325 modules and 11,847 replayed safe declarations, including 7,369 theorems. It records 1,356 axiom reports and 203,671 differential test frames. Replay uses the Lean kernel with each module's imports. Differential tests are finite checks of the implementations. Three supplemental modules for the grouped lower bound were compiled separately and are outside this archive.

**CONDITIONAL.** The [Go KV prototype](engine/README.md) has separate engineering policies and no transferred competitive guarantee. Among 577 recorded engine trials, 222 use one Go client with Pebble, RocksDB and LMDB. The rotating workload shows lower write volume with delayed rewriting, but higher space use and a longer write tail. The sustained mixed run shows greater write amplification than RocksDB. The [report](evaluation/RESULTS.md) includes all configurations, repeat counts and 18 additional compaction-debt measurements. The large working set exceeds the process limit and fits in host memory.
