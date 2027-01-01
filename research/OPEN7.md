# Open 7　LSM 和 General 的最优竞争比

**OPEN · 不限输入长度的精确值仍未知。** [Mathieu 等期刊稿第 23 页 §5.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23)列出的第七问要求最好的竞争比。已经有常数保证，但上下界之间仍有空隙。下表只列本仓库有书面论证支持的区间，研究进展按能检查的结论报告。

| 模型 | 确定性最优比 | 随机最优比，输入事先固定 |
|---|---|---|
| LSM，按件内各键的最新版本计价 | [大于 1.804101](../scheduling/patient.md)，[不超过 3.27](../scheduling/couple.md) | [大于 1.30201713](../scheduling/survival_tree.md)，不超过 3.27 |
| General，允许次可加的联合报价 | [至少 2](../scheduling/hidden_tree.md)，[小于 8.463144](../decline/general/THIN.md) | [至少 2](../scheduling/hidden_tree.md)，小于 8.463144 |

每个数的比较对象都是同一输入上允许任意重叠、拆分和空步重建的最优离线覆盖。上界是有具体在线算法可以保证的费用倍数。最优比按上确界定义。下界 2 表示对每个小于 2 的保证都有反例，不要求存在单个输入取到 2。随机列以算法内部随机性取期望，直接使用确定性算法也给出这一列的上界。不能把上述最坏情况倍数读作某个数据库的平均提速。

## 不限批数的进展

* LSM 的[随机等待下界](../scheduling/survival_tree.md)为 $1/c$，其中 $2(1-c)e^c=1$ 且 $0<c<1$。只用一种正权和零价覆盖，每键至多两版。对满足[分组等待条件](../scheduling/survival_policy.md)的输入，有无需分组标记的随机策略。层间分离趋于无穷时，这一受限类的最优比恰好趋于该下界。若同时活跃的正键至多三个，另有[严格超过 1.2867 的下界](../scheduling/rolling_anchor_lower.md)。
* General 的[多层隐藏选择](../scheduling/hidden_tree.md)对任意高度 $h$ 给出随机下界 $2h/(h+1)$。输入可全在运行前固定，已出现集合也可保持恒价。更强的[逐条插入构造](../scheduling/singleton_tree.md)证明，每个非空批恰好一条新记录时，随机和确定性下界依然都是 2。构造依赖联合折扣，普通 LSM 的下界没有随之改变。
* 若总成本要控制在离线写费的 $\alpha$ 倍加读费的 $\beta$ 倍以内，[分开计费的必要条件](../scheduling/separate_costs.md)给出 General 必须有 $\alpha\ge2$，LSM 必须有 $\alpha\ge 2-\beta+\beta e^{-1/\beta}$，其中 $\beta\ge1$。后者在满足附加条件的分组等待类上渐近精确。
* 给定任意精度，可以为不限制价格、记录数和输入时长的 [LSM](RANDOM_RESTART.md) 和 [General](GENERAL_PRODUCTS.md) 构造逼近最优值的随机在线策略。算法根据已见输入决定下一段需求解的有限博弈，不需要事先知道最优常数。尚无从该构造算出最优常数的统一误差界。
* 若每帧把全部历史写成一件的价格有已知有理上限 $W$，则 [LSM](FULL_PRICE.md) 和 [General](GENERAL_PRODUCTS.md) 的确定性和随机最优比均可计算到任意精度。只看 $H+1$ 帧造成的误差至多 $(W+1)^2/H$。这不要求限制单批大小。
* 若 $W$ 不超过 $W^3+11W^2-70W-185=0$ 的正根（约 5.95853），则 LSM 与 General 都有[精确的确定性最优比和匹配算法](FIVE_FRAMES.md)。例如 $W=3$ 时，最佳比为 $1+(\sqrt{13}-1)/6$，$W=5$ 时约为 1.520518。这里 $W$ 以一次读取一件为单位。
* 若 $W\le2$，LSM 和 General 的[随机最优比](RANDOM_TWO.md)也有精确公式，$W=2$ 时约为 $1.145497$。允许任意多批旧记录继续具有正价。
* 去掉价格限制，但每次非空插入后仍有效、仍有正价的旧版本至多来自一个历史批次，LSM 的[确定性和随机精确比](ONE_COHORT.md)为 $1+1/\sqrt2$ 和约 $1.259257$。只用两把键也能达到这两个下界。多允许一个旧批次，最优比分别严格超过 $1.75$ 和 $1.2867$。

## 已经能精确回答什么

**PROVED · 手证。** 若从空状态出发，整条输入最多两次非空到达，批大小、查询次数和价格均不限，LSM 和 General 的确定性最优比均为 $3/2$，随机最优比均为 $1+1/(4\sqrt e-1)$。允许两批之后继续降价。[完整证明和不同的起始计价](../scheduling/two_total.md)也给出了逐帧概率更新算法。

[每轮全并前至多两批](../scheduling/two_arrivals.md)和[三批](../scheduling/three_prices.md)研究了另一种受限对手。它可以跨许多轮继续插入。仅允许[合写后追加的单锚规则](../scheduling/gate_lower.md)也有精确值。这些问题的输入限制各不相同。

## 接近原题需要什么

* **构造更好的算法。** LSM 的[调度证明](../scheduling/couple.md)和[长轨迹核查](../scheduling/scan_opt.md)处理逐版本降价。General 的[区间询价算法](../decline/general/THIN.md)还需处理无法按记录相加的折扣。
* **找出对任何算法都困难的输入。** LSM 的[逐日插入](../scheduling/prelude.md)与[两种离线布局](../scheduling/patient.md)给确定性下界。随机下界只能使用不观察在线实际行动的输入。General 的[隐藏子集](../scheduling/hidden_subset.md)在最多 17 个非空批次时已能超过 1.30，但依赖普通 LSM 没有的报价自由度。
* **控制有限问题与无限问题之间的误差。** [整数价格与有限博弈](NORMAL_FORMS.md)说明最佳比可以写成有限值的上确界。[受限 LSM 与 General 的归约](../decline/general/STACK_TAGS.md)给出跨模型的四倍关系。固定记录总数后，[有限动作归约](FINITE_ACTIONS.md)能精确描述确定性 LSM 的最优代数数，并把 General 和随机情形算到给定误差。[LSM 的分组方法](BATCH_SIZE.md)和[General 的坐标构造](GENERAL_PRODUCTS.md)都允许只限制非空批数，放开每批大小，并计算到给定精度。甚至在不限制批数时，LSM 也只需研究每键至多两版、第二版恒为零价的输入。但从有限批数逼近任意批数的误差仍未知。

## 证据范围

在仓库根目录运行 `python -B verify.py --open7` 可一次复核 12 组有限结果。该命令不需要第三方依赖，另有[可选实数不等式检查](../REPRODUCING.md#一次复核第-7-问的主要数值)。

上述最新数字以手证为主，可运行程序用于核查算式、有限分类或实现。早期较宽的[有限精度 LSM 上界](BALANCE.md)有单独的 Lean 证明。最新区间没有端到端 Lean 证明，也没有外部同行评审结论。参见[复跑命令](../REPRODUCING.md)、[九问对照](SECTION_51.md)与[文献边界](LITERATURE.md)。
