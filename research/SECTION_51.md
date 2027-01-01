# 原论文九条开放问题逐项核对

按 [Mathieu、Rajaraman、Young、Yousefi 的期刊稿第 23 页 §5.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23) 的列举顺序编号。与[本项目最初的四项任务](PROGRESS.md)不是一一对应。将每条多目标问题作为一整条计，否定答案计为回答。这里统计的是已有书面论证的范围，不表示新颖性鉴定、同行评审或者全部形式化。

**本项目给出 6 条完整论证，另 1 条已有外部答案，2 条尚无完整结论。** 第 8 条的硬容量部分已有精确确定性比，固定有限权比且容量充分大时也有精确随机比，Min-Sum 在每轮至多一、二或三批时，每个固定有限正批重比均有严格改进。第 7 条有常数竞争，最优值未定。

| 编号 | 原文所问的大意 | 本项目能支持的判断 | 证据与限制 |
|---|---|---|---|
| 1 | 硬 $k$，能否同时控制在 $O(\min(k,\log^*m))$ | **否** | [分组构造](SHORT_LOWER.md)在 $\ln m=O(k^7\ln k)$ 的固定长度上仍迫使任意随机策略遇到期望比至少 $\ln k+\ln\ln k-o(1)$ 的输入。单条正整数插入，手证及[局部 Lean](HostPath.lean) |
| 2 | 用 $k$ 件与最多 $h\le k$ 件的最优方案比，能否达到 $O(k/(k-h+1))$ | **是** | [超限才推进时钟](AUGMENTATION.md)，确定性 $4(k+1)/(k-h+1)$，同一条路径同时比较全部 $h$。降权及定义 1.2 LSM 也适用。确定性有匹配阶下界。手证、[局部 Lean](../real/OverflowBound.lean) |
| 3 | 硬 $k$ 的随机比能否为 $o(k)$ | **外部已有肯定答案** | [SciDis 固定稿 §4](https://github.com/OleSpjeldnas/scidis-discoveries/blob/8c189fd0b65ea12c058050cc675c7ad297bac36b/discoveries/randomized-k-component-dynamization-k-over-log-k/paper.md) 已给 $o(k)$。本项目以[子调用重量上限](HARD_BUDGET.md)进一步确定最优主项 $(1+o(1))\ln k$，并给出[分开计价和有限参数](K_UPPER.md)、[所有策略的下界](K_LOWER.md)及 $k=2$、[$k=3$](THREE_SLOTS.md)、[$k=4$](FOUR_SLOTS.md)、[$k=5$](FIVE_SLOTS.md)、[$k=6$](SIX_SLOTS.md)、[$k=7$](SEVEN_SLOTS.md) 精确值，以及[更高容量的改进上界](RESET.md)，不把原答案计为本项目独立解决 |
| 4 | 无记忆随机算法能否达到 $O(k)$ | **是** | [逆重抽样与强制吸收](MEMORYLESS.md)，期望至多 $k$ 倍。只读当前无序覆盖及新批，固定权、预先固定输入。手证、[局部 Lean](../real/PivotDrift.lean) |
| 5 | 一般 Min-Sum 能否常数竞争 | **是** | [确定性 3 倍](BALANCE.md)，包括空批重建和一般覆盖对手。[实数及前缀因果 Lean](../real/MeterExact.lean) |
| 6 | 定义 1.6 的严格 newest-first 能否达 $O(\log^*m)$ | **否** | [禁止空批重建时的下界](../bounds/README.md)为 $\tfrac12\log_2 m$，相同正重亦成立，随机化也不能达到所问目标 |
| 7 | [LSM 和 General 的最佳竞争比](OPEN7.md) | **部分** | [总计至多两次非空到达](../scheduling/two_total.md)时两模型均为确定性 $3/2$、随机 $1+1/(4\sqrt e-1)$。不限批数时，LSM [精确报价和逐帧整数近似](../scheduling/couple.md)均有 $327/100=3.27$ 手证，另有[长轨迹精确离线对照](../scheduling/scan_opt.md)，[有限精度](BALANCE.md) $2+\sqrt3$ Lean，[General](../decline/general/THIN.md) 小于 8.463144（手证，论文 R1–R3 下共用 $O(m\log(m+1))$ 次区间询价，[误差可达 $2^{-17}$](../decline/general/THIN.md)）。两者的[确定性下界](../scheduling/carry_lower.md)均超过 1.79214，每键至多两版。放宽批数可得[超过 1.7925，正批总重比小于 6.31](../scheduling/branch_lower.md)。[单锚博弈](../scheduling/gate_lower.md)的值为 1.792511658875336…，[跨多批保留旧键](../scheduling/persistent.md)使 LSM 下界严格超过 1.7925188。[分日插入](../scheduling/prelude.md)使 LSM 严格超过 1.80409，[结合预写](../scheduling/patient.md)后严格超过 1.804101，General 加上跨键折扣后[严格超过 1.81595](../scheduling/prefix_price.md)。对预先固定的输入，两者的[随机下界](../scheduling/rolling_anchor_lower.md)都超过 1.2867，只有两种正权时仍超过 1.2859。General 另有[隐藏子集](../scheduling/hidden_subset.md)下界，严格超过 1.312897。[只撤销后缀的 LSM 归约](../decline/general/STACK_TAGS.md)给出两种最佳比至多四倍的关系。[整数价格等价与有限博弈](NORMAL_FORMS.md)缩小了候选输入类。固定记录总数后，[有限动作归约](FINITE_ACTIONS.md)能精确描述确定性 LSM 的最优代数数，并把 General 和随机情形算到给定误差。原题最佳常数没有闭合。若仅问渐近阶则两者均为常数阶 |
| 8 | 限制正批重量比后两种目标可否改进 | **部分** | 硬容量、固定 $W$、允许零重非空批时，[确定性精确 $k$、随机 $\ln k+\ln\ln k+o(1)$](EQUAL_POSITIVE.md)。每个固定有限 $W$ 及充分大 $k$ 时，[随机最优值精确为 $d_k$](LARGE_SPREAD.md)，包括 $k\ge128,W\le1024$ 和[指数范围 $k\ge4096,W\le e^{k/512}$](EXPONENTIAL_SPREAD.md)。充分大的 $k$ 已扩展到 [$W\le(\ln k)^{bk}$（任意固定 $b>0$）](MULTILEVEL.md)，甚至允许 [$b=\ln\ln\ln k-64$](GROWING_SPREAD.md)。任意 $k\ge2$，限制[正批最小分离倍数](SEPARATION_LINEAR.md)也有精确值 $d_k$。[任意正批重比](HARD_BUDGET.md)下的随机最优比也有相同主项，次项仍有差距。[四件](FOUR_SLOTS.md)、[五件](FIVE_SLOTS.md)、[六件](SIX_SLOTS.md)与[七件](SEVEN_SLOTS.md)在任意批重及等正重时随机最优值相同。无零重非空批另有[确定性 $2W$](BOUNDED_RATIO.md)。Min-Sum 每轮最多两批时从 $1+1/\sqrt2$ 降到 [17/11](EQUAL_WAIT.md)（正批等重）。[每轮最多三批](THREE_EQUAL.md)时，等正重最优比为 1.648101285…，仍严格低于[任意批重三批精确值 1.753269722…](../scheduling/three_prices.md)。[等重四批和六批](EQUAL_BURSTS.md)下界分别超过 1.64925、1.6503。[每轮四至六批的等重上界](EQUAL_TREE.md)分别为 1.75、1.76、1.775，均严格改善。每轮至多一、二或三批时，[每个有限正批重比都严格改善](FINITE_SPREAD.md)。[任意到达](SPREAD.md)是否严格改进、$k\ge8$ 的一般硬容量随机比是否严格更大，仍待定 |
| 9 | 降权及 LSM 两种模型离线是否总有最优 newest-first 方案 | **否** | [三次插入反例，命题 4](../bounds/README.md)，对 Min-Sum 和硬容量均成立。转成该形式的建造损失另有上界 |

前四条只收建造费并执行文件数硬上限。第 5 到 7 条每步另收显示文件数。第 8、9 条同时涉及两种目标。随机界均以预先固定输入为准。$m$ 只计非空批次，重量为零的非空批次仍计入。

[证明边界](../formal/README.md) · [复现](../REPRODUCING.md) · [文献来源](LITERATURE.md) · [权利和工具参与说明](../NOTICE.md)
