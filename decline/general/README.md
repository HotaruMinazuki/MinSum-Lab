# General Min-Sum 的确定性算法

[只撤销后缀的 LSM 归约](STACK_TAGS.md)适用于确定性和随机算法。执行 `python -B -m decline.general.check_stack_tags` 复查在线输出、离线比较和区间询价。

[沿用原池文件](LAZY.md)让新暂存包先依靠已有覆盖，仅在必要时写额外文件。上界小于 9.51988。执行 `python -B -m decline.general.check_lazy` 和 `python -B -m decline.general.audit_lazy 2800` 复核。

[合入边界件](ABSORB.md)把上界降到 10.1016 以下。使用 `from decline.general.absorb import Absorb, AbsorbIntervals`。执行 `python -B -m decline.general.check_absorb` 核对边界和接管情况。

[按未完成量扫描](RESERVE.md)给出确定性竞争比小于 10.20 的手证。`from decline.general.reserve import Reserve, ReserveIntervals` 可导入两个版本。执行 `python -B -m decline.general.check_reserve` 核对预留额和比较路径。

[到期文件预算](BOUNDARY.md)给出此前小于 10.53 的手证。`from decline.general.boundary import Boundary, Intervals` 导入完整价表和连续区间两个版本。执行 `python -B -m decline.general.check_boundary` 复查。

精确给出完整价表时，旧版[前缀扫描与独立等待](PREFIX.md)的确定性竞争比小于 10.62。以 `from decline.general.prefix import Prefix` 导入，然后在同一实例上逐步调用 `advance(row)`。执行 `python -B -m decline.general.check_prefix` 核对逐事件预算、任意覆盖路径及小规模离线最优。该上界由手证得到。

若按论文 General 同时保留 R1、R2、R3，可以只询当前的连续批次区间。下表各程序都允许历史价格下降。

| 方案 | 询价保证 | 竞争比上界 |
| --- | --- | --- |
| [LazyIntervals 和 LazyMeasured](LAZY.md) | 累计 $O(m\log(m+1))$，精确或绝对误差至多 $2^{-17}$，空批零次 | $<9.51988$ |
| [MeasuredIntervals](MEASURED.md) | 累计 $O(m\log(m+1))$，绝对误差至多 $2^{-17}$，空批零次，无已付价反馈 | $<10.1016$ |
| [AbsorbIntervals](ABSORB.md) | 累计 $O(m\log(m+1))$，仅精确报价，空批零次，无已付价反馈 | $<10.1016$ |
| [ReserveIntervals](RESERVE.md) | 累计 $O(m\log(m+1))$，仅精确报价，空批零次，无已付价反馈 | $<10.20$ |
| [Intervals](BOUNDARY.md) | 累计 $O(m\log(m+1))$，仅精确报价，空批零次，无已付价反馈 | $<10.53$ |
| [Few](FEW.md) | 总计 $O(m)$，空批也可能询价 | $11.962$ |
| [Measured](FEW.md) | 同上，允许绝对误差 $1/128$ | $11.986$ |
| [Representative](REPRESENTATIVE.md) | 任意前缀至多 $1777m$ 次，允许误差和空步询价 | $11.997$ |
| [Three](LINEAR.md) | 每个非空批至多三次，空批零次 | $738$ |
| [Quoted](ONE.md) | 每个非空批至多两次，空批零次 | $959$ |
| [One](ONE.md) | 首个非空批与空步零次，其他非空批各一次，另用已付新件反馈 | $959$ |
| [Two](TWO.md) | 每个非空批至多两次，直接输出当前调度状态 | $1054$ |
| [Blind](BLIND.md) | 每个非空批恰一次，空步零次，无价格反馈 | $2000$ |

输出为按非空批编号的整数位掩码。程序可从项目根目录导入。回调参数为从零起算的非空批次半开区间，纯读步仍须向 Few、Measured 和 Representative 提供当前回调。下例由定重前缀和自动计算询价结果。

~~~python
from decline.general.boundary import Intervals
from decline.general.few import Few
from decline.general.linear import Three
from decline.general.one import Quoted
from decline.general.blind import Blind
from decline.general.representative import Representative

algorithms = [Intervals(), Few(), Three(), Quoted(), Blind(), Representative()]
prefix = [0]
for fresh in (3, 5, None, 2):
    if fresh is not None:
        prefix.append(prefix[-1] + fresh)
    for alg in algorithms:
        print(alg.advance(fresh is not None, lambda a,b: prefix[b] - prefix[a]))
~~~

允许免费观察已经实际提交的新增件时，最坏期望查询数仍须至少 $m-O(1)$，见 [线性下界](TWO.md)。[Blind](BLIND.md) 的最坏单步次数和总次数主项均已最优。无已付价反馈时，即使固定次模价格也需要[多次大集合查询](WIDTH.md)。去掉 R2 后，普遍常数竞争要求 [指数级最坏期望值查询](ORACLE_LOWER.md)。如果提供完整价格表，则仍有下面的完整算法。

**PROVED（手工证明，局部形式核验）。** [统一证明](NATURAL.md) 给出 $6532014/554125<11.788$ 的竞争界。要求原集合建造价有限非负、对并次可加、对已可行集合时间非增。允许重叠组件和空批重组。算法只需要当前及过去的价格表。[周期跳跃](FAST.md) 保持完全相同的逐步覆盖，显式调度与整周期平移次数为 $O(T(m+1))$，其中 $T$ 是总步数，$m$ 是非空批数。输入本身为稠密子集价格表，仍可能随记录数指数增长。

## 在项目根目录使用

~~~python
from decline.general import Fast, Natural, run_tables

rows = [
    (0, 2),
    (0, 2, 3, 4),
    (0, 2, 2, 2),
    (0, 1, 2, 2, 2, 2, 2, 3),
]
trace = run_tables(iter(rows))
print(trace.covers, trace.build, trace.read, trace.cost)

online = Fast(check=True)
for row in rows:
    cover = online.advance(row)
    print(cover)
assert online.trace().cost == trace.cost
~~~

记录从最低位起按批次依次占用新位。第 $t$ 行的第 $s$ 个元素是位掩码 $s$ 对应的完整原始集合价格，行长为 $2^{|U_t|}$。行长不变说明本步纯读或只有价格变化。一次增加多个新位表示一个多记录批。接受整数、分数字符串及 `fractions.Fraction`。相邻行须对旧掩码保持价格不涨。

* `run_tables(rows, check=True, keep=True)` 返回项目的 `sim.model.Trace`。默认逐对检查 R1，并保留每步覆盖。关闭 `keep` 可以只保留各项统计。
* `Fast(check=False, keep=False)` 是流式周期跳跃版，默认假设输入已满足 R1，保留在线状态和汇总费用。开启 `check` 将在每一行增加 $O(4^n)$ 的逐对核验。需要历史覆盖时可开启 `keep`。
* `Natural(check=False)` 展开每次虚拟交出，保留完整核验历史。对极小正价和长序列应优先使用 `Fast`。

## 审计

在本目录复现主要核验。

~~~powershell
python -B check_api.py
python -B check_linear.py
python -B check_few.py
python -B check_one.py
python -B check_two.py
python -B check_blind.py
python -B check_representative.py
python -B oracle_lower.py
python -B width.py
lean -j1 Deferred.lean
lean -j1 Minimal.lean
lean -j1 Blind.lean
lean -j1 Representative.lean
lean -j1 WidthObstruction.lean
python -B check_fast.py
python -B check_natural.py
python -B old_endpoint.py
lean -j1 OldComparison.lean
lean -j1 Natural.lean
lean -j1 Fast.lean
~~~

[公共入口对照](check_api.py) 在 157 组小输入上核对集族 DP、矩形覆盖 DP、逐事件解、加速解和原价独立评分。[本批样本](api.log) 的最大实测比为 $40/21$，有限样本不能给出一般上界。另有 [多步交叉](fast.log)、[比较路径付款](natural.log)、[旧料寿命枚举](old_endpoint.log) 及局部 [旧料引理](old-lean.log)、[精确总账](natural-lean.log)、[跳跃关键不等式](fast-lean.log) 的 Lean 核验。算法事件与连续时间积分的对应见手工证明。

## 前序方案和反例

保留 [48、17.401 与加权 15.986 的独立复核](REVIEW.md)、[逐原子筛查](ATOMIC.md)、[每个真实寿命只付一次旧料](OLD.md)、[单件续用](SINGLE.md) 和 [同刻双续用](PAIRED.md)。[整文件错误强化反例](atomic_counter.py) 针对一条不成立的筛查不等式。[跳跃稿第 5 节](FAST.md) 给出轻件长期滞留时不能平移全部时钟的反例。各版参数与付款规则应配套使用。
