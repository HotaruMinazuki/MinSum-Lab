# Min-Sum 数学模拟器

## 硬容量、无记忆策略与范围深度

~~~python
from sim.model import frames, run, score
from sim.overflow import Overflow
from sim.bounded_ratio import BoundedRatio
from sim.pascal import Minimax, RangePacking

xs = [7, 3, 0, None, 1, 0, 4]
machine = Overflow(3)
path = [machine.step(f) for f in frames(xs)]
print(score(xs, path, 3).cost, machine.t)
print(run(xs, BoundedRatio(3), 3).cost)
print(run(xs, Minimax(3), 3).build)
print(run(xs, RangePacking(3)).cost)
~~~

[硬容量时钟](overflow.py)接收当帧，不接收比较方的容量。最后一行按建造加读取计费。零表示占槽的新对象，None 表示没有新对象。[无记忆策略](memoryless.py)的接口为 `step(k, current, batch)`，后两项使用冻结集合，元素为带权的 Row，当前覆盖是文件的集合。一次决策返回新的覆盖。用 `transitions` 可枚举所有分支。[分组下界测试](check_short_lower.py)另用精确的几何停时博弈、缩小的嵌套路径和有理参数上界。[等正重测试](check_expansion.py)逐帧核对单位展开、零重叶段和整批采样。[三文件精确界](three_slots.py)有独立的[全平移检查](check_three_slots.py)，可用 `run(xs, ThreeSlots())` 运行策略。[四件策略](four_slots.py)可用 `run(xs, FourSlots())`，任意非负权重。[五件策略](five_slots.py)可用 `run(xs, FiveSlots())`。[六件策略](six_slots.py)可用 `run(xs, SixSlots())`，另有[有理区间和全平移检查](check_six_slots.py)。[多层核算](check_reset.py)覆盖四至八件及全部子层的增长费。[额外一件的构造](spare_slot.py)用文件位掩码输出各备选路径。硬容量回归入口见[复核指南](../REPRODUCING.md)。

## 等重和输入化简

~~~python
from sim import run
from sim.equal_wait import EqualWait

print(run([8, 8, 8, 0] + [None]*20, EqualWait()).cost)
~~~

[ThreePrices](three_prices.py)实现[任意批重每轮三批的最优策略](../scheduling/three_prices.md)，运行 `python -B -m sim.check_three_prices` 检查截距和逐帧费用。该控制器和回放只需标准库。

[ThreeEqual](three_equal.py)达到[等正批重三批精确值](../research/THREE_EQUAL.md)。运行 `python -B -m sim.check_three_equal` 复算四次代数数上的分支证书、端点和回放。

[ThreeWait](three_wait.py)用于[正批等重且每轮最多三批](../research/THREE_WAIT.md)。运行 `python -B -m sim.check_three_wait` 检查上界和下界。

[EqualWait](equal_wait.py)只适用于[正批等重且每轮最多两批](../research/EQUAL_WAIT.md)的对手，不能替代任意输入下的通用算法。[计时核对](check_equal_wait.py)含 17 条路径的下界证书，[化简核对](check_reductions.py)检查克隆、取整和权比换算。

## 逐帧搬运

~~~python
from sim.incremental import Incremental
from sim.phased import Phased

runs = Incremental(2)
for rows in ([2, 4], [1, 3], [], []):
    payment = runs.tick(rows)
    print(payment.moved, payment.files, payment.pending)

db = Phased(2)
db.tick([(1, 72), (2, 80)])
db.tick([(1, None)])
assert db.scan() == [(2, 80)]
~~~

第一种输入是排好序的单位行，保留重复值。第二种输入以整数为键，值为整数或墓碑 None。每次 tick 都回答一次探测计费的查询。额外的 scan 用于验证。运行 [check_incremental](check_incremental.py) 与 [check_buckets](check_buckets.py) 重放测试。详见[增量归并](../research/INCREMENTAL.md)和[按键版本](../research/BUCKETS.md)。

## 其他入口

[当前键责任划分 DP](../research/OWNERS.md)允许不可变文件重叠，支持整数块费。运行 python -B -m sim.check_owners 核对固定样本和页实验全部前缀。[Cold](cold.py) 是[标准 7 倍和宽泛块费模式](../research/FILE_COUNT.md)的参考实现。

这是独立的 Python 3.11+ 研究模拟器。除可选 SciPy 交叉检查外只用标准库。工作目录为上一级 MinSum-Lab。公式、适用范围和反例见 [PROOFS.md](PROOFS.md)，因果下界与离线取整见 [DUAL.md](DUAL.md)。

## 首次复现

以下命令在上一级目录执行。实验文件会按同名写入。若希望保留初始日志，将 --output 指向新位置。

~~~powershell
python -B -m unittest -v sim.test_sim
python -B -m sim.audit --output sim/logs/audit_core.json
python -B -m sim.audit --milp --output sim/logs/audit.json
python -B -m sim.dual_audit --output sim/logs/dual_audit.json
python -B -m sim.experiments --figure --stress --output sim/logs
lean sim/Projection.lean
lean sim/DualCore.lean
~~~

最后两条只需 Lean 4.19.0 自带的 Std。若未安装 Lean，可查看 [投射核验日志](logs/lean.txt) 与 [对偶核验日志](logs/dual_lean.txt)。--milp 需要 SciPy 与 NumPy，使用数值优化交叉检查另一种整型规划建模。关闭该选项可以运行其他全部精确校验。

## 计费与数据

~~~python
from sim import (
    run, optimum, opt_cost, compact_cost, cover_dp, brute, interval_optimum,
    newest_optimum, AdaptiveBinary, Binary, GreedyDual, KV, Decay,
    verify_dual, verify_kv_reads, score,
)

xs = [None, 0, 7, (1, 2), None]
a = run(xs, AdaptiveBinary())
z = optimum(xs)
print(a.cost, a.build, a.read, a.covers)
assert z.cost == opt_cost(xs) == cover_dp(xs).cost == interval_optimum(xs).cost
assert z.cost == compact_cost([0, 7, 3], [1, 1, 2])

kv = [KV("x", 10, expires=3), KV("y", 10), KV("z", 1)]
assert brute(kv).cost == cover_dp(kv).cost == optimum(kv).cost == 26
assert newest_optimum(kv).cost == 27
assert optimum(kv, k=2).cost == 21
assert newest_optimum(kv, k=2).cost == 31
assert run(kv, GreedyDual(2)).cost == 31
alg = run(kv, AdaptiveBinary(), lift=True)
assert verify_kv_reads(kv, alg.covers) == 6

changing = [Decay(10, ((3, 0),)), 10, 1]
assert optimum(changing).cost == 26
assert verify_dual([2, 1], [[3], [1, 2]]).value == 6
~~~

| 输入 | 解释 |
|---|---|
| None、空元组、空列表 | 一个空批查询，仍可付费重组 |
| 0 | 新的非空零权记录，必须被逻辑覆盖 |
| 5、"1/3"、Fraction | 非负精确权。拒绝二进制浮点，避免阈值或比分比较误差 |
| (1, 2) | 同一批两条不同记录，各自具有一个位 |
| Decay(10, ((3, 1), (5, 0))) | 第 3 步起降到 1，第 5 步起降到 0，均为绝对时刻 |
| KV("k", 20, expires=6, tombstone=2, value="v") | 物理收费为指定大小，第 6 步开始按墓碑收费 |
| KV.delete("k", 2) | 新的显式删除版本，大小为 2 |

同键版本按序号排序。记录版本从 0 开始编号，组件为正整数位掩码。集合并用按位或，空批在 step 中是位掩码 0。输入权重 0 产生非零掩码。组件集合可以重叠，不允许同一集合在同一时刻被重复列举。实际读写均从最终覆盖核算。k 设置后，Trace.cost 仅计建造，Trace.read 仍保留观测值。run(...,keep=False) 不保留整条覆盖路径。Trace.peak_build 记录单步峰值建造费，Trace.max_components 记录最多组件数，Trace.builds 记录新建组件的总次数。

## 选择离线求解器

| 接口 | 适用范围与界限 |
|---|---|
| opt_cost(xs) | 基础固定权 Min-Sum，压缩掉空批后 $O(m^2)$，只返回费用。fast=False 恢复立方递推 |
| compact_cost(weights, reads) | 同上，每个 reads 值包含本步查询且至少为 1，不展开极长纯读尾 |
| optimum(xs, k=None) | 返回完整见证。基础模型走树形 DP，KV 和 Decay 自动切换到端点枚举 |
| newest_optimum(xs, k=None) | 仅严格 newest-first 比较类。扩展模型下不能冒充任意覆盖的最优解 |
| brute(xs, k=None) | 逐路径深搜所有覆盖，限 3 个版本，默认上限 100 万节点 |
| cover_dp(xs, k=None) | 不需要结构假设，最多 4 个版本，逐时可处理重叠和任意新建 |
| interval_optimum(xs, k=None, stats={}) | 逐事件起止点枚举与逐记录最短路，最多 128 个事件，默认上限 200 万节点。更适合事件少、批大的输入 |
| score(xs, covers, k=None) | 逐步检查给定覆盖的合法性与费用，给定路径不代表在线 |
| verify_dual(xs, rows) | 校验任意覆盖 Min-Sum 的区间下界证书，失败时返回违约区间和组件 |
| OnlineDual().step(weight) | 基础固定权，输入批重或 None。返回当前前缀的精确 OPT、分批对偶增量及各后缀最大最优根 |
| dual_rows(xs) | 基础固定权的精确对偶，按记录返回各步分配 |
| declining_rows(xs) | 降权与论文 LSM 的因果下界证书，逐步产生对偶 |
| declining_certificate(xs) | 任意降权的下界与离线可行上界，差至多累计掉权，不要求版本数很小 |

节点超限报 SearchLimit，不把上界或启发式运行当作精确 OPT。brute 与 cover_dp 的 partition=True 或 no_idle=True 分别限制为分区或禁止空批改动。后者允许当步有写时作任意覆盖动作。基础模型将非空批作为不可分单位仅用于基于定理 4.1 的快速求解，直接枚举始终以记录版本为单位。

## 接入新在线策略

~~~python
from sim import run, union
from sim.adversary import Evaluator, beam, exhaustive, mutate, shrink

class MyPolicy:
    def step(self, t, batch, cover, weight):
        if not batch:
            return cover
        return (batch | union(cover),)

ev = Evaluator(MyPolicy)
finite = exhaustive(ev, (None, 0, 1, 4), max_len=5)
seen = beam(ev, depth=8, width=12)
trial = mutate(ev, seen.xs, seed=783, steps=100)
print(finite.ratio, trial.ratio)
print(shrink(trial.xs, lambda xs: ev(xs).ratio >= trial.ratio))
~~~

step 每次只收到当前时刻、当期批、上一步虚拟覆盖和建造费用函数。第一步 t=1。策略返回本步的最终覆盖，无需另报费用。run 接受迭代器，不提前吸取下一批。用户策略应自行遵守在线性，模拟器不会隔离访问全局变量。每次运行用新策略实例。自动对抗搜索的缓存假定策略是确定性的。

- 直接传入 KV 时，默认 weight(S) 是论文组件内去重费用。
- lift=True 让 online policy 在全局降权实例上运行，再按 [冻结投射](PROOFS.md) 变成任意覆盖的 LSM 解。策略拿到的是虚拟覆盖，Trace.covers 存的是最终物理覆盖。
- GreedyDual(k) 按原图 8 的 oldest-tight 规则执行，默认经第 3.3 节的后缀恒等映射。它只在 $k$-Component 目标下作为基线。
- Binary 把每个非空批当成一个计数单位。AdaptiveBinary 严格按图 3 的 t & -t 时钟、所有足够轻的组件以及至少两组件才合并的规则执行。大新批可以留在合并外，此时另外合并多个轻旧组件。空批也参与时钟。
- PooledRent、MatureRent、AllMature 是用于证伪的候选。它们的一般常数保证已被明确反例否定。

另存一份 mypolicy.py，暴露一个无参构造器，便可在命令行接入同一组搜索。对扩展实验自定义策略默认采用 lift=True。

~~~powershell
python -B -m sim.experiments --candidate mypolicy:MyPolicy --only search --output sim/logs/custom
~~~

## 已证明的在线策略与复核

| 接口 | 使用限制与说明 |
|---|---|
| [Measured](measured.py) | `run(xs, Measured(fixed=True))` 处理静态加性，`run(xs, Measured())` 处理逐记录降权，`run(xs, Measured(), lift=True)` 处理论文 LSM。采用当前有限精度报价和服务截短，分别保证 3 和 $2+\sqrt{3}$。见[证明](../research/BALANCE.md) |
| [resident_dp](resident.py) | 只须覆盖全局当前版本的更强比较方，可保留旧版本、重叠及冗余文件，默认整块费。最多 3 个版本，返回最优费用与文件轨迹。按全局有效价收费，允许对手省去过时行 |
| [Deadline](deadline.py) | 精确非负数的整件调度。固定成本和降权直接传入 run，论文 LSM 使用 lift=True |
| [dyadic.Controller](dyadic.py) | 与 5 倍证明一致的有限精度报价接口，允许末位误差。参见 [实数定理](../research/REAL.md) |
| [Scalar](scalar.py) | 只按当前标量和堆决定，支持按批句柄传入稀疏降价和变查询量 |
| [SparseLSM](stream_lsm.py) | 有键、过期、删除和归并来源的流式输出，用 collect=True 清掉没有最新版本的旧件。见[示例和计费](../research/STREAM.md)及[整件回收](../research/RECLAIM.md) |
| [Capped、Packed](capped.py) | 有扇入或同时可见件数约束的变体。适用范围见[约束说明](../research/CAPS.md) |
| [General](general.py)、[Suffix12](oracle12.py) | 非可加的集合价另设接口，见[集合计价](../research/GENERAL.md)和[区间询价](../research/INTERVAL.md)。离线按 set_dp 与 rectangle_dp 交叉检查 |
| [Threshold](../scheduling/threshold.py) | 固定权 3 倍调度。该目录还提供[允许降价的调度](../scheduling/threshold_dynamic.md)和[跳步实现](../scheduling/threshold_fast.md) |

以下命令依次重放精确算术路径、资源上界、流式状态、完整与回收路径的成对比较，以及集合价的独立验证。大规模参数用于压力测试，缩小 long、random 和 sparse 可快速检查。

~~~powershell
python -B -m sim.controller_audit --depth 5 --random 4000 --kv 1000
python -B -m sim.capped_audit --random 1500
python -B -m sim.scalar_audit --depth 5 --random 2500 --demand 1500 --long 300000 --out sim/logs/scalar.json
python -B -m sim.stream_lsm_audit --depth 5 --random 3200 --long 240000 --out sim/logs/stream_lsm.json
python -B -m sim.reclaim_audit --depth 5 --random 3200 --long 240000 --out sim/logs/reclaim.json
python -B -m sim.general_audit --small 1000 --wide 2500 --out sim/logs/general.json
python -B -m sim.oracle12_audit --small 1100 --large 1850 --buckets 15000 --sparse 2048 --out sim/logs/oracle12.json
~~~

[Lean 重放](../formal/README.md)另有独立的输入生成和逐帧比对。机器定理的对象是 Lean 内的定义，Python 实现的一致性来自有限样本和单独的表示论证。

## 结果与边界

**PROVED（给定有限运行）**　[精确审计](logs/audit.json) 汇总不同求解器一致性、泛覆盖投射和逐键一致性检查。[单元测试](logs/unit.txt) 留存边界条件。可选的 MILP 验证结果只作为数值交叉检查。

**PROVED（给定有限运行）**　[区间对偶审计](logs/dual_audit.json) 含 5,461 条静态输入与 2,137 条动态轨迹，检查每个已观察前缀能否保留原先对偶、紧起点是否单调以及离线取整的费用补差。1,709 条动态轨迹另与精确最优作比较。取整并不总是最优。

**PROVED（给定有限输入）**　[工作负载结果](logs/cases.csv) 逐行区分 Min-Sum 与 k-Component。标注为空的 OPT 表示该行只测执行，未估算竞争比。稀疏大流、合并债务、设备读写、持久性与 CPU 是不同指标，本表只给数学费用。工作负载见 [families.py](families.py)。按原文第 2.2 节的证明终点 $2^{17}$ 运行 D=2 输入，Adaptive-Binary 建造费为 $4\cdot 2^{18}$。图 5 图注的较短时刻 $2^{16}$ 不会触发最后一次合并。

**PROVED（给定有限集合）**　[搜索结果](logs/search.json) 中 exact_argmax 严格遍历字母表 None、0、1、4 上长度 0 到 6 的 5,461 条输入。其他字段分别是自适应束搜索、定种子变异、最佳停机前缀以及固定阈值下的局部缩减。缩减后另验逐一删除最小性，未保证全局最短或全局最大比。

**DISPROVED**　[两类信用策略反例](logs/failures.json) 的一般证明在 [PROOFS.md](PROOFS.md) 第 7 节。

**OPEN**　精确最小竞争常数仍未确定。工程上，记录位掩码、大整数、重放当前键版本、精确全局权重和完整路径都需要真实 CPU 与内存。本目录不声称实现了生产存储引擎或实际设备性能突破。

## 两个不同的受限问题

* [硬容量随机化](../research/K_UPPER.md)只计建造，输入须预先固定。传入可复现随机数发生器只用于实验。理论使用独立均匀位。[对数上界](../research/HARD_ENTROPY.md)用 `sim.hard_entropy.policy(k)`，有限容量参数可选 `finite=True`。调用 `competitive_bound(parameters(k))` 时，两个函数都从 `sim.hard_entropy` 导入。`Layer.bound` 保留早期逐层相加的界。
* [渐近主项](../research/HARD_BUDGET.md)用 `sim.hard_budget.BudgetK(k)`。逐次全并后向子调用传递严格重量上限，根层无大小限制。可传入 `factor=3` 等整数核对特定门槛。
* [全并前最多两次到达](../scheduling/two_arrivals.md)仍计 Min-Sum，第三次提前到达会抛出异常。接受何种输入与策略的输出有关。

~~~python
from random import Random
from sim import run
from sim.hard_random import RandomK, parameters
from sim.two_arrivals import TwoArrivals

xs = [8, 9, 13] + [None]*10
assert run(xs, TwoArrivals()).cost == 91
hard = run(xs, RandomK(2, Random(173)))
assert hard.max_components <= 2
assert hard.cost == hard.build
print(parameters(2)[2].bound)
~~~

~~~powershell
python -B -m sim.check_hard_random
python -B -m sim.check_hard_entropy
python -B -m sim.check_hard_budget
python -B -m sim.check_two_arrivals
~~~
