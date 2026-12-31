# 文献核对、问题边界及检索记录

**CONDITIONAL（检索范围截至 2026-12-30 UTC）** 在下列可核对材料中，未找到已给出定义 1.1 的任意输入、纯乘法常数竞争上界的其他原文。新结果应直接按定理及证明评判。索引会滞后、合并版本、漏收网页和未发表手稿，检索不证明首创。本仓库没有外部同行评议结论。

## 1　核对基准

基准是 Mathieu、Rajaraman、Young、Yousefi 的 [作者所存期刊稿](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf)。对照了 [arXiv 的版本历史](https://arxiv.org/abs/2011.02615)、[SODA 2021](https://epubs.siam.org/doi/10.1137/1.9781611976465.135) 与 [ACM TALG 2024](https://doi.org/10.1145/3672614)。下表编号沿用作者稿。$n$ 为总步数，$m$ 为非空步数。

| 原文位置 | 原文的结论或问题 | 这里如何使用 |
|---|---|---|
| [§1.2 定义 1.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=4) | 批次按对象不交。非负权。当前集合族并集恰为全部已到对象。按与上步的集合差收费，随后每组件收一单位。每步不可依赖未来价格、批次或终点。 | 比较路径可拆分、重叠、留副本、空步重建。求和从空状态开始。单独区分硬件的 WAL 与物理 I/O。 |
| [定义 1.2](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=5) | 逐版本非增加性权。LSM 在每件内只计各键的最新版本，过期按不更重的墓碑。General 的集合价格满足次可加 R1、删去旧前缀后不涨价 R2（全量集合例外）、随时间不涨价 R3。 | 这三个变体仍覆盖全部历史版本。区分一般覆盖和大写 General 集合费用。全量清墓碑需另核实 R1 至 R3，不能直接套用 LSM 定理。 |
| [§1.3 与 §2](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=7) | Adaptive-Binary 在步 $t$ 用整除 $t$ 的最高二次幂做阈值。定理 2.1 上下界合为 $\Theta(\log^* m)$。引理 2.9 构造针对该算法。 | 多次纯读也要走时钟。不得把该构造当成全部在线算法的下界，也不把固定权定理直接延伸至变权。 |
| [§3](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=14) | 定理 3.1、3.2 是每步至多 $k$ 件、仅最小化建造的确定性紧界 $k$。Greedy-Dual 可处理降权。定理 3.9 的递归方案处理 General 的硬上限目标。 | 这些算法单列测试。硬上限和每次都付读费是不同的比较问题。 |
| §3.3 定理 3.5 | 将 newest-first 降权算法保比转到 LSM。 | 本文运行的池可能不连续。另证[冻结投射](FIVE_WHOLE.md#7从降权到带更新的-lsm)及[机器实现](../formal/LSM.lean)。 |
| 定义 1.6、§4 定理 4.1 | 固定权离线最优可同时满足 newest-first 和 lightest-first，Min-Sum 与硬 $k$ 的时间复杂度分别可达 $O(n^3)$ 与 $O(kn^3)$。 | 定义 1.6 的 newest-first 禁止空步重建。lightest-first 的非空步约束与空步选择另列。固定权结构支持区间 DP。降权及 LSM 另用一般覆盖求解器。 |
| [§5.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23) | 提问 Min-Sum 常数、严格 newest-first 的 $O(\log^* m)$、LSM 和 General 的最好比值、受限批重比、以及降权和 LSM 的离线结构。另有硬 $k$ 的随机化与资源增强问题。 | 常数存在及有限精度实现见[阈值证明](BALANCE.md)，另有[整件调度](FIVE_WHOLE.md)。空步禁令和离线反例见[限制证明](../bounds/README.md)。第 8 条的分母限于正重批，[等正重下界](EQUAL_POSITIVE.md)使用这个区别。[有限博弈和整数输入](NORMAL_FORMS.md)用于第 7 条。[单次打断的精确比](EQUAL_WAIT.md)和[正批重比的作用](SPREAD.md)用于第 8 条。阶数界不确定最小系数。 |
| [§5.2、§5.3](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=24) | 讨论全量清除、单步建造上限、按键路由、过滤器、外存、估价与工程调整。 | 分开考察[代价与限制](LIMITS.md)、[区间估价](INTERVAL.md)与实测。全量重建、目录、压缩、块读写均需明确是否入账。 |

[九条问题的逐项判断](SECTION_51.md)单独列出。第一问的[有限长度分组下界](SHORT_LOWER.md)沿用本项目[几何停时分布](K_LOWER.md)，组间改为付费重写、组内使用两个宿主。资源增强使用本项目整文件服务段的区间性质，无记忆算法沿用作者稿的秩与前后向收费。二项式日程连接 [Bentley–Saxe](https://www.sciencedirect.com/science/article/pii/0196677480900152) 的经典方法。有界正批重的随机切换另依赖下文所列 SciDis 路线。[三件精确值](THREE_SLOTS.md)沿用平移与区间点对，在本项目分账公式上增加子调用的节省和最后一次跨越时的两件下界。各篇标注独立的假设和归属。

## 2　后续工作及可能的重复

检索使用原题、作者名、Min-Sum Dynamization、decreasing weights、newest-first dynamization、adaptive binary、k-Component Dynamization、LSM merge compaction、logarithmic method、competitive ratio 与 constant 等组合。查阅网页、预印本及 arXiv 全文检索结果，另按两项论文 DOI、预印本标识及 Bigtable 预印本追踪引用。参见[可复跑的请求](citation_snapshot.py)和[保留的原始元数据](citations.json)。不同检索服务的数量不能相加。

* [OpenAlex W3095586412](https://openalex.org/W3095586412) 把会议、期刊和预印本归到同一工作，本次返回 4 项施引记录。该工作索引日期是 2021 年，不宜据此断言期刊发行于 2021 年。[Semantic Scholar](https://www.semanticscholar.org/paper/38cb5725a735c6d67bdc77168ed1fa8e1f339508) 按期刊 DOI 返回 6 项。会议 DOI 的单独接口返回 404，这不表明无人引用。Bigtable 的计数字段与逐条列表亦可能不一致。快照保留查询路径和状态码，未抓取付费全文。
* [How to Grow an LSM-tree?](https://arxiv.org/abs/2504.17178)（[SIGMOD 2025](https://doi.org/10.1145/3725310)）研究层数与容量增长以及 Vertiorizon。它处理空间与读写权衡，不能凭基准提升推出逐输入对任意覆盖 OPT 的定理。
* [The Price of Order in the Logarithmic Method](https://arxiv.org/abs/2608.06388)（2026）在插入型强物化栈、顺序合并和前向扫描下分析累计写量与最坏单次读量的乘积。成员查询和有序查询的最优乘积分属 $\Theta(n\log^2 n)$ 与 $\Theta(n\log^3 n)$。计费与操作集合均有变化，不能推得这里总和竞争比的超常数下界。
* [随机化硬容量手稿网页](https://www.alphaxiv.org/abs/2612.randomized-k-component-dynamization)及 [SciDis 2026-12-25 固定版本原文](https://github.com/OleSpjeldnas/scidis-discoveries/blob/8c189fd0b65ea12c058050cc675c7ad297bac36b/discoveries/randomized-k-component-dynamization-k-over-log-k/paper.md)。已按 Git 对象逐字节核对原文（paper.md 对象 b70a8b7de8cdd44599cd1b90a074feedcaa69b62）。该文 §4 给出预先固定输入、非负固定权、硬 $k$、只计建造的期望界 $(1+o(1))k/\ln k$。原文自述为 AI 辅助研究，未经外部评审和机器证明。其 §5 所列 166 是文中那组参数首次优于 $k$ 的数值位置，不是所有算法的下界。页面别名不当作普通 arXiv 编号。
* 再推导了该稿 §4.1 至 §4.3 的投影、区间递推、混合差分非负性和 §4.7 的平移覆盖概率。采用同一思路后，本项目在[另文](K_UPPER.md)给出不同的全并计价与进度更新，并用[分布下界](K_LOWER.md)对任意覆盖算法处理 §5 的随机下界问题。在[剩余重量与熵分析](HARD_ENTROPY.md)中，利用同一平移的后缀命中概率控制传给各子层的旧重，再用离线写入次数计数，得到 $(1+6/\pi^2+o(1))\ln k$ 的上界。[子调用重量上限](HARD_BUDGET.md)进一步按几何门槛强制全并，用上限的收缩将主项系数降到 1。两项均为项目手证，不作优先权断言。这几项结论只涉及对应的硬容量问题。固定文件数且不计读的策略不能直接用作一般 Min-Sum 的上界。

## 3　相邻理论及迁移条件

* [Online Bigtable Merge Compaction](https://arxiv.org/pdf/1407.3008) 把栈式后缀归并与二叉搜索树相联。区分定理 1 的栈高度限制，定理 2 的结构关系，定理 3 在每步写量受读频率常数倍约束下的线性读价，以及定理 4 的有界独立同分布输入。任意大权、稀疏读与对手停机不满足这些统计或逐步条件。将栈转成树很有用，套用受限竞争比则需要额外假设。
* [Competitive Analysis via Regularization](https://epubs.siam.org/doi/10.1137/1.9781611973402.32) 所涵盖的带服务费集合覆盖提供通用随机化路线。原文 §1.3 给出在本问题上的 $O(\log^2 n)$ 换算。本文用同一不可变集合的一次连续存续作为一列，构造同时满足全部列约束的价格，省去通用在线覆盖的频率参数。参照 [Buchbinder–Naor 原始对偶综述](https://www.cs.toronto.edu/~bor/2421s21/papers/buchbinder-naor-text.pdf)。
* [Dynamic TCP Acknowledgment](https://doi.org/10.1145/380752.380845) 和 [多斜率租赁](https://arxiv.org/abs/0802.2832) 解释了何时以一次购买替换逐时租金。对可重叠候选的同一条记录，独立的购物阈值无从确保多次付款合法。这里用不同时间表相遇时的出生区间不交来约束付款。
* [Bε 树的插入与搜索权衡](https://cs.au.dk/~gerth/papers/soda03.pdf) 将更新缓存、批量下推，节点分支和缓冲影响块传输。[Buffered Repository Tree](https://www3.cs.stonybrook.edu/~bender/newpub/ArgeBeDe05-sicomp.pdf#page=17) 支持批量插入和取出同一键的一组记录。其查询可取走数据，不能等同于保留版本的 KV Get。
* [The Limits of Buffering](https://epubs.siam.org/doi/10.1137/110842211) 是外存动态成员问题在指定参数下的更新和查询下界。[RUM](https://users.cs.utah.edu/~pandey/courses/cs6530/fall22/papers/indexdesign/rum.pdf) 是读、更新和内存开销的设计假说。二者均不能单独判定某条输入的累计写费加组件读费与离线最小值之比。
* [What Does Dynamic Optimality Mean in External Memory?](https://arxiv.org/abs/2201.01742) 讨论带缓冲的传播树和介于静态与动态最优之间的比较类。Jello 树的静态最优和一类输入的动态最优均有指定基准。本文的按文件向上取整证明不允许离线比较方随意改用别的 I/O 组织或免费缓存。

## 4　对照系统及读写指标

[Monkey](https://stratos.seas.harvard.edu/publications/monkey-optimal-navigable-key-value-store) 的过滤器预算分配、[Dostoevsky 和 Fluid LSM-Tree](https://nivdayan.github.io/dostoevsky.pdf) 的层内 run 数选择，都使不同文件在实际工作负载下的边际读取成本不再相同。这为单列探测数、过滤、范围扫描和点查尾延迟提供了依据。[TurtleKV](https://arxiv.org/abs/2509.10714) 的自适应读写组织及 [SplinterDB](https://www.usenix.org/conference/atc20/presentation/conway) 的 NVMe 设计也是系统参照。文献对照不等于在本机重跑这两套系统。

本机实测的外部基线是 RocksDB、Pebble 和 LMDB。RocksDB 的 [leveled](https://github.com/facebook/rocksdb/wiki/Leveled-Compaction)、[universal](https://github.com/facebook/rocksdb/wiki/Universal-Compaction) 和 [write stalls](https://github.com/facebook/rocksdb/wiki/Write-Stalls) 说明重叠、写放大和停顿的权衡。[Pebble 术语表](https://github.com/cockroachdb/pebble/wiki/Glossary) 区分文件、层和读写路径。[LMDB 文档](https://lmdb.readthedocs.io/en/latest/) 对映射文件、同步和事务的说明有助于解释映射上限、驻留集及磁盘实际分配量的差异。具体配置和计费范围以仓库中的驱动、日志及报告为准。
