# 四个原题与后续外存目标

[论文 §5.1 九问](SECTION_51.md) · [Open 7 区间和精确子问题](OPEN7.md) · [中文首页](../README.md) · [英文首页](../README.en.md) · [结论与反例](STATUS.md) · [复核指南](../REPRODUCING.md)

**目标 A 已达到。** 对一般 Min-Sum，给出了确定性常数竞争算法、可执行实现及 Lean 证明。一般最优常数、所有工程约束和跨设备性能仍需分别判断。以下只标可核验的里程碑，不用百分比估计开放问题的剩余难度。

| 研究问题 | 已有证明或实验 | 部分完成与待解 |
|---|---|---|
| OPEN 1　一般 Min-Sum | ✅ [常数存在，确定性 3 倍](BALANCE.md)　✅ [有限精度实现和 Lean](../real/MeterStream.lean) | ⬜ 最小确定性比在 [$(1.7906,3]$](../scheduling/fixed_prefix.md) 内。[两批](../scheduling/two_arrivals.md)、[三批](../scheduling/three_prices.md)已有精确值，[四批下界](../scheduling/burst_lower.md)又严格更高 |
| OPEN 2　LSM | ✅ [覆盖、删除、过期降价](PHYSICAL.md)　✅ [精确或逐帧整数报价，$3.27$ 手证](../scheduling/couple.md)　✅ [有限精度，$2+\sqrt3$ 倍 Lean](../real/MeterDisk.lean) | ⬜ 最佳常数未知。当前墓碑仍要保存，旧值不能复活 |
| OPEN 3　限制合并 | ✅ [禁止纯读重组的对数损失](../bounds/README.md)　✅ [限扇入的紧阶](LIMITS.md)　✅ [最轻优先上界](../decline/lightest/PROOF.md)　✅ [有界批重的增量搬运紧阶](INCREMENTAL.md) | 🟨 [部分移交的离线求解](OWNERS.md)已实现。[动态范围深度对全扫描的紧阶](RANGE_DEPTH.md)已得。点查询与一般部分移交的完整在线差距仍开放 |
| OPEN 4　可实现性 | ✅ [标准整块计费，含输入 7 倍](FILE_COUNT.md)　✅ [每键一项和空间回收](PAGED.md)　✅ [三种成熟引擎实测](../evaluation/RESULTS.md)　✅ [覆盖写的限速调度与线性空间](BUCKETS.md) | 🟨 单行写最坏搬运已达紧阶。多行更新、低 CPU、低尾延迟和生产环境优势仍需研究 |
| 后续　外存动态最优性 | ✅ [允许按未来顺序重排的下界](LAYOUT.md)　✅ [按阶段核对排序 I/O](../layout/README.md) | ⬜ 指定缓冲树及路由限制下，仍须另做比较 |

**论文第 7 问的补充。** 全量写价有界时，[LSM](FULL_PRICE.md) 和 [General](GENERAL_PRODUCTS.md) 的确定性和随机最优比都可算到任意精度。上限在约 5.95853 次单件读取以内时，[精确公式](FIVE_FRAMES.md)同时适用于确定性 LSM 和 General。不超过 2 时，[随机精确公式](RANDOM_TWO.md)也适用于两者。LSM 在[只留一批旧正价头](ONE_COHORT.md)时的两种精确值不要求限价。不限价格时，[LSM](RANDOM_RESTART.md) 和 [General](GENERAL_PRODUCTS.md) 已有任意逼近最优的随机策略，最优常数本身仍未知。

**[RocksDB 分层选文件](../picking/README.md)是新增的工程问题。** 稳定区间下有确定性精确值、单冲突集随机精确值及等槽离线求解器。已在实际库上做终点清算对照，跨区间合并的一般最优策略仍未解决。

**论文九问与项目四项分开统计。** 本项目对[§5.1 的第 1、2、4、5、6、9 条](SECTION_51.md)给出书面论证。第 3 条此前已有 SciDis 的答案。沿其点对方法继续研究，得到[三件](THREE_SLOTS.md)、[四件](FOUR_SLOTS.md)、[五件](FIVE_SLOTS.md)、[六件](SIX_SLOTS.md)、[七件](SEVEN_SLOTS.md)精确值、[更高容量的有限上界](RESET.md)和[任意固定权的随机最优主项 $(1+o(1))\ln k$](HARD_BUDGET.md)。另有[额外一个位置对离线重写费的尖锐界](SPARE_SLOT.md)。第 7、8 条保留未决部分。[随机策略的下界](../scheduling/frontier_lower.md)已提高到严格超过 1.2647，适用于固定权 Min-Sum、LSM 和 General。第 7 条中，LSM [每个正批仅一个等重正键](../scheduling/survival_tree.md)就能使随机最优比严格超过 1.30201713。其[分组等待输入](../scheduling/survival_policy.md)还有渐近匹配的随机策略。活跃正键至多三个时，两模型的[随机下界](../scheduling/rolling_anchor_lower.md)均严格超过 1.2867。General 的[多层隐藏选择](../scheduling/hidden_tree.md)把确定性与随机下界都提高到 **2**，[每批一条记录](../scheduling/singleton_tree.md)仍成立。其[单层构造](../scheduling/hidden_subset.md)在至多 17 个非空批次时已超过 1.30。[逐日插入的下界](../scheduling/prelude.md)使 LSM 严格超过 1.80409，[结合预写](../scheduling/patient.md)后严格超过 1.804101。早先的[前缀折扣](../scheduling/prefix_price.md)给出 General 确定性下界 1.81595。[General 确定性上界](../decline/general/THIN.md)已降到 8.463144 以下，论文 R1–R3 下用 $O(m\log(m+1))$ 次精确区间询价即可。[受限 LSM 归约](../decline/general/STACK_TAGS.md)把两种最佳比的差距限制在四倍内。第 8 条在硬容量下给出[确定性精确值和随机下界](EQUAL_POSITIVE.md)及[固定权比、大容量的精确随机值](LARGE_SPREAD.md)。[新范围](EXPONENTIAL_SPREAD.md)包括 $k\ge4096$ 且 $W\le e^{k/512}$。对充分大的 $k$，已知 [$W\le(\ln k)^{bk}$（任意固定 $b>0$）](MULTILEVEL.md)，甚至允许 [$b=\ln\ln\ln k-64$](GROWING_SPREAD.md)，均取等号。允许整体权比无上限时，[正批两两分离](SEPARATION_LINEAR.md)给出另一类等式。零重批能否占槽对结论有影响。等正批重 Min-Sum 的确定性最优比从[每轮两批的 17/11](EQUAL_WAIT.md)升至[每轮三批的 1.648101285…](THREE_EQUAL.md)。[第四批严格提高最优值，六批下界超过 1.6503](EQUAL_BURSTS.md)，同样适用于任意到达。每轮一至三批时，[每个固定有限批重比均严格改善](FINITE_SPREAD.md)。每轮四至六批时，[等重及其邻域严格改善](EQUAL_TREE.md)。第 7 条的[等价输入类](NORMAL_FORMS.md)与第 8 条的[权比范围](SPREAD.md)单列。第 1 条的[分组下界](SHORT_LOWER.md)与第 2 条的[额外文件容量](AUGMENTATION.md)分别说明，在同样的文件上限下缩短输入不能保证迭代对数竞争比，增加容量则有明确的逐输入保证。

**增量合并的进展。** 在每批正整数总重至多 $B$、每帧一次查询的模型，允许未完工的文件继续建设，所有中间复制都付费。存在总成本至多 49 倍的算法，峰值搬运达到常数竞争所需的 $\Theta(B(1+\log_{B+1}m))$ 阶。带覆盖和墓碑时，给定按行寻址的常驻键目录，分段策略用线性空间并保持总费用至多 69 倍，单行更新时也达到峰值紧阶。证明包含[局部 Lean 核验](../formal/README.md)和完整手证。这些系数没有换算成实际设备加速比。

**怎样看 3、7 和外存下界。** 3 对应固定权的原始建造加文件数。7 另收整块输出和合并源读取，双方每件每查询都付探测费。允许缓存免费命中并把未来连续查询的值预先排进同页后，比较方更强，给出随每页槽数增长的下界。没有把这些数字当作真实设备加速比。

**版本和来源。** [v1.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v1.0.0) 固定了最初的核验结果，后续工作记录在主分支。[硬容量扩展](K_UPPER.md)沿用 [SciDis 手稿](LITERATURE.md)中的部分技术，只计建造费，单列于四项原题之外。项目署名、工具参与和引用方式见[说明](../NOTICE.md)。目前没有独立同行评议结论。
