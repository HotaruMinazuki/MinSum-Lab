# 固定权 3 倍的 Lean 证明与单遍控制器

**Lean 4.19.0 和 Std。** 输入是两两不交的有限版本批次，每条记录只插入一次，具有固定非负有理权重。每次查询收取每文件 1 单位读费。文件首次出现或间断后重新出现时，按其记录总权重收费。对任意合法比较路径，确定性控制器逐前缀满足

$$
\operatorname{build}_{\rm ALG}+\operatorname{read}_{\rm ALG}
\le 3\bigl(\operatorname{build}_{\rm cmp}+\operatorname{read}_{\rm cmp}\bigr).
$$

比较件可重叠、拆分或重组，可在空输入步变化。没有初始余额、加法项、最小正权下界或预知的公共分母。每条记录只在出生时需要报价。纯零批、批内零记录、空批和空输入均在定理范围内。

## 1　使用接口

入口为 [TSCDriver.lean](TSCDriver.lean)，命名空间为 `Ticket.Threshold.Runs`。`begin` 是初始状态，`update i current batch prices` 在从 0 开始的第 i 步更新状态，用结果的 `.frame` 读取文件列表。参数 `prices` 是从版本编号到 `Ticket.Machine.Raw.Fractional.Fee` 的函数。每个值由自然数分子、正整数分母及分母为正的证明组成。一次更新只访问 `batch` 中的编号。完整有限序列可直接调用 `stream xs prices`。

| 定理 | 结论 |
|---|---|
| `Runs.three_at` | 给定能表示所有输入权重的任意正公共分母，输出合法，实际总费用至多任意比较路径的 3 倍 |
| `Runs.stream_three` | 自动以输入分母的最小公倍数表达同一结论 |
| `Runs.causal` | 前 n 批相同，且这些批次中的每条记录权重相同，两条输入的前 n 次输出严格相同。允许分数表示不同 |
| [TSAll.lean](TSAll.lean) 的 `Threshold.three` | 未压缩网格控制器的完整正确性和竞争界 |
| [TSExact.lean](TSExact.lean) 的 `Threshold.online_scale` | 分子和分母同时扩大任意正整数倍，每步输出列表逐项不变 |

定理中的费用用整数计价。对于公共分母 q，文件建造费取分子总和，每次读取文件计 q。把不等式两边除以 q 即得到上式。离线序列的定义见 [RawInput.lean](../credit/RawInput.lean) 的 `Covers`，线上合法性和费用比较合为 [TSThree.lean](TSThree.lean) 的 `Three`。

## 2　证明结构

1. [TSLog.lean](TSLog.lean) 记录版本、单位高度、发放和服务时刻。已执行的服务按实际时刻收费，截断时未执行的服务转为出生凭据。每单位只有在上次服务完成后才可重新获发。同刻执行的服务满足历史区间互斥。由 [Tickets.lean](../formal/Tickets.lean) 和 [Column.lean](../formal/Column.lean) 的逐列比较，可为任意重叠覆盖提供下界。
2. [TSData.lean](TSData.lean) 和 [TSBox.lean](TSBox.lean) 证明各文件未完成量受剩余截止长度控制。调度器只对新完成的单位补发。以前的预约即使被接管，已发的服务仍保留。池内还保留根文件下一次补发需要的额外余额。
3. [TSScan.lean](TSScan.lean) 和 [TSPlan.lean](TSPlan.lean) 由剩余外件数递归。每锁定一件就按新截止接管触及的其他池，始终只扩展同一个前缀，结束时只物化一次。逐次转移同时证明库存守恒、时序和余额。对任意不超过文件造价的非负收费函数成立，因此可改用只对新文件付费的实际收费函数。
4. [TSArrival.lean](TSArrival.lean) 和 [TSWake.lean](TSWake.lean) 分别处理新批和旧预约。同一时刻到期的池先取截止最晚者。对方截止不晚于本次续约基准，故第一轮即可接管全部平局。每格先收新批，再处理仍到期的预约。
5. [TSSettle.lean](TSSettle.lean) 的每格结论是实际费用加下格势能，至多本格势能加新凭据数的三倍。[TSAll.lean](TSAll.lean) 将它从空状态拼成完整轨迹。步内无新输入时物理件数不增加，[Snapshot.lean](../credit/Snapshot.lean) 将多格轨迹压回原始查询，同时控制读取和建造费用。

### 零档

总重为正的批次中的零记录与该批同行。纯零批与旧零档合成一个待附载文件。只要本格没有发出新服务，若该文件非空，就对其最新批次的首条记录发一个本格读取凭据。若旧服务也在本格执行，其发放时间必早于该记录出生，故两者不能占用同一比较件的相同读费。具体见 [TSArchive.lean](TSArchive.lean)。

一旦发出新服务，先尝试把零档附入本来就要写的新文件。若没有新文件，[TSHost.lean](TSHost.lean) 证明剩余预算可支付至少一个输出文件的整件重写。无锁定前缀时，原主件的未完成量不超过原截止余量，其已完成量刚获补发，主件重量因而不超过本轮预算。有锁定前缀时，预算已按前缀全额预留。[TSChoose.lean](TSChoose.lean) 按这个条件选择宿主，[TSSeal.lean](TSSeal.lean) 证明只修改唯一选中的文件，并保持所有时钟和服务不变。

### 升分母和压缩

[TSDilate.lean](TSDilate.lean) 至 [TSExact.lean](TSExact.lean) 将每单位服务替换成连续 k 格，证明阈值比较、排序、平局、零档选择及查询端点完全一致。[TSBoundary.lean](TSBoundary.lean) 加强到隐藏状态也严格对应。[TSFraction.lean](TSFraction.lean) 每步只取旧分母和新批分母的最小公倍数，升格时只转换现有状态。

[TSJump.lean](TSJump.lean) 允许直接跳过没有输入和预约的整段时间。[TSCSpan.lean](TSCSpan.lean) 以连续区间编码同版本的相邻服务，区间记录编号、最低高度、发放时间、起始时刻和长度。每个区间内服务时刻递增、单位高度递减。升格仅需相应整数乘法，预约时每段只切一次。[TSCEq.lean](TSCEq.lean) 通过对齐两个区间的公共前缀判等，即使切分不同也无须逐单位展开。[TSCDriver.lean](TSCDriver.lean) 证明单遍区间版的输出与原证明中的控制器完全一致。

## 3　复核与边界

本次干净重编译已通过，共 62 个模块，其中本组 39 个。核对了 176 个不同定理打印的公理依赖，包括 9 个指定关键定理。只出现 `propext`、`Classical.choice` 和 `Quot.sound`。

在 `scheduling` 目录执行 `python -B check_ts.py`。脚本把所需源码复制到本目录下的独立临时目录，按依赖顺序单线程编译并检查打印的定理公理。见[脚本](check_ts.py)和[日志](threshold_full_lean.log)。[TSCExamples.lean](TSCExamples.lean) 有三类示例。连续接管的六批输入最后输出两件，版本集合为 $\{0,1,2,5\}$ 与 $\{3,4\}$。另有分母为 $10^{120}$ 的大分子输入以及全零输入。大分母示例的单条正权大于 2。

本组证明只涉及固定非负有理权重。它与[实权手工算法](threshold.md)共用截止扫描和收费思想，但输出时点及零档实现有差异。网格版的每步实际输出取该步最后一格事件处理后的快照，右端点的事件归于下一步。扫描对等号也有自己的固定优先级，纯零档可以强制重写宿主。上述证明未断言手工算法的 Python 程序与 Lean 程序逐步相同。

区间版不按金额展开存储，也不遍历空白时间格。若很小的正权反复到期，仍可能有很多实际预约。本组 Lean 结论没有把[平移周期跳跃](threshold_fast.md)纳入证明，也没有给出独立于最小正权的运行时间上界。竞争界衡量本模型定义的文件建造和读取费用。
