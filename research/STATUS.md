# 结论、假设与反例

以 [Mathieu 等的作者稿](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf) 为定义基准。下文的 $m$ 是非空批次数。**PROVED** 表示给出了证明，带 Lean 标记的行另有机器证明入口。**CONDITIONAL** 明确额外条件。**DISPROVED** 指特定命题被反驳。**CONJECTURE** 指有待证明的设想。**OPEN** 只说明此处未解决。检索记录及文献边界见[文献核对](LITERATURE.md)。本项目没有外部同行评议结论。

## 常数存在性与最小常数

| 状态 | 命题与限制 | 复核 |
|---|---|---|
| **PROVED · Lean** | 定义 1.1 的一般覆盖，任意非负实数固定权，有前缀因果的确定性 3 竞争算法。允许空批重建。无加法项 | [阈值证明](BALANCE.md)、[数学定理](../real/MeterExact.lean)、[可执行版本](../real/MeterStream.lean) |
| **PROVED · Lean** | 固定有理权可只在到达时读取一次精确值并达到 3。仅在出生时给一次有限精度近似有另一条 $3+3/d$ 上界。允许重复精化时达到 3 | [接口对照](THREE.md)、[有理数程序](../real/FractionThree.lean) |
| **PROVED · 手证** | 逐版本非增权、论文 LSM 及仅覆盖当前头的对手，确定性上界 $(5+\sqrt3)/2$，兼容逐帧提高精度的整数观测 | [预留读取费](../scheduling/cushion.md) · [精确算术测试](../scheduling/check_cushion.py) · [观测误差复核](../scheduling/check_measured_cushion.py) |
| **PROVED · 手证** | 上述两类询价的确定性保证先降至 $47/14$，再到 $67/20$、$133/40$、$83/25$、$33/10$、$82/25$、$3271/1000$ 和 $327/100=3.27$ | [两件择一](../scheduling/dual_owner.md) · [三次试算](../scheduling/three_scans.md) · [退回预留](../scheduling/reclaim.md) · [联合转交](../scheduling/joint_seed.md) · [预留余额](../scheduling/pledge.md) · [留件结算](../scheduling/sidepay.md) · [允许再试](../scheduling/recall.md) · [两件联合结算](../scheduling/couple.md) · [困难样本的离线最优](../scheduling/scan_opt.md) |
| **PROVED · 手证** | 上述模型早期算法的确定性上界 $(5+\sqrt5)/2$ | [转交规则](../scheduling/relay.md)、[有限精度延伸](../scheduling/measured_relay.md)、[有理数核验](../scheduling/check_relay.py) |
| **PROVED · Lean** | 逐版本非负非增权、定义 1.2 的文件内去重 LSM 均有 $2+\sqrt3$ 上界。每次只给当前的有限精度近似即可 | [动态定价](BALANCE.md)、[实数及前缀因果](../real/MeterExact.lean) |
| **PROVED · Lean** | 允许对手只覆盖全局当前版本、保留或抛弃过时行，同样达到 $2+\sqrt3$。删除与过期只保留必要标记，不能让旧值复活 | [比较路径](PHYSICAL.md)、[当前头](../real/MeterDisk.lean) |
| **PROVED · 手证与有理核算** | 固定加性权确定性最优比严格超过 1.7906。至多 270,075 次单记录插入，永不降价 | [27 行归纳](../scheduling/fixed_prefix.md) |
| **PROVED · 手证** | 确定性最优比严格超过 1.7754，每轮最多四次到达、总计至多 97 次正权插入就够。每个随机算法都存在预先固定的有限输入，使期望比严格大于 1.2647。均允许任意覆盖和空步重建 | [确定性](../scheduling/burst_lower.md)、[随机化与两组有理证书](../scheduling/frontier_lower.md) |
| **PROVED · 手证和有理线性计算** | 任意批重、每次在线全并前至多三批，最优确定性比为四次方程给出的 $1.753269722\ldots$。允许第四批会再次严格提高 | [三批精确值](../scheduling/three_prices.md)，上界的四组区域使用 Z3，未做 Lean 形式化 |
| **PROVED · 手证** | [Open 7](OPEN7.md) 中整条输入至多两次非空到达，LSM 和 General 均有确定性精确值 $3/2$ 和随机精确值 $1+1/(4\sqrt e-1)$ | [任意批大小和后续降价](../scheduling/two_total.md) · [独立离线对照](../scheduling/check_two_total.json) |
| **PROVED · 手证** | 固定权 Min-Sum，若每次在线全并前至多有两个非空到达，确定性最优比恰为 $1+1/\sqrt2$ | [受限对手](../scheduling/two_arrivals.md)，输入许可取决于在线输出 |
| **PROVED · 手证与精确代数证书** | 正批等重时九次以内的插入迫使确定性比至少 $1.648101285\ldots$。这是每轮最多三次非空到达的精确值，最多两次时精确为 $17/11$ | [三批](THREE_EQUAL.md)、[两批](EQUAL_WAIT.md)、[权比界](SPREAD.md) |
| **PROVED · 手证与有理证书** | 正批等重且每轮至多四、五、六批时的确定性上界分别为 1.75、1.76、1.775，均严格低于任意批重四批的下界 | [动作树与多轮复算](EQUAL_TREE.md) |
| **PROVED · 手证与有理证书** | 等重时第四批严格提高确定性最优比。每轮最多六批、至多十二次等重插入就能排除 1.6503 | [分支证书](EQUAL_BURSTS.md) |
| **PROVED · 手证** | 全量写价不超过两次读取时，LSM 和 General 不限批数的随机精确值。上限恰为 2 时约为 1.145497 | [共用圆弧的随机策略](RANDOM_TWO.md) · [任意覆盖核查](../sim/check_arrival_phases.json) |
| **PROVED · 手证** | 每次非空到达时，剩余的旧正价头来自至多一批。不限价格的 LSM 确定性、随机精确值约为 1.707107、1.259257。多允许一个旧批时两者都严格上升 | [单旧批与两旧批](ONE_COHORT.md) |
| **PROVED · 手证** | LSM 和 General 的全量写价上限不超过约 5.95853 次单件读取时，不限长度的确定性精确比。任意有限有理上限下，LSM 的确定性和随机值均可按任意精度计算 | [五帧算法与匹配下界](FIVE_FRAMES.md) · [离线对照](../sim/check_five_frames.json) · [三帧算法](THREE_FRAMES.md) · [时间和批大小截断](FULL_PRICE.md) · [运行记录](../sim/check_full_quote.json) |
| **PROVED · 手证** | General 限非空批数或限全量写价均可计算到任意给定精度。解除两种限制后，仍可构造任意逼近最优值的随机策略 | [按记录成员关系建立的坐标](GENERAL_PRODUCTS.md) · [分配与转移核查](../sim/check_general_products.json) |
| **PROVED · 手证** | 不限批数、大小和价格的 LSM 可构造任意逼近最优的随机策略，针对预定输入。不需要预知最优值，未算出该值 | [随机分段](RANDOM_RESTART.md) |
| **PROVED · 手证** | LSM 的最优比可限每键至多两版，第二版必为零价。固定非空批数时，批大小、时间、价格无界，确定性和随机最优比都可作任意精度计算 | [代理记录与误差](BATCH_SIZE.md) · [分组和抽样检查](../sim/check_batch_atoms.json) |
| **PROVED · 手证** | 固定记录总数，时间与价格无界。确定性 LSM 最优比为可计算的实代数数，General 及两者随机比可计算到任意指定误差。记录总数无界时仍有 $2m-1$ 次建造的等价策略（$m>0$） | [有限动作归约](FINITE_ACTIONS.md) · [分数复核](../sim/check_action_game.json) |
| **PROVED · 手证** | LSM 和 General 求最优值可限整数价格。随机 General 只需整数单调且单元素恒为 1，随机 LSM 只需二值初价、有理墓碑费 | [等价输入与有限博弈](NORMAL_FORMS.md) |
| **PROVED · 手证** | 固定权 Min-Sum，每轮限制为一、二或三批时，每个固定有限正批重比均严格改善最优比，无需预知权比 | [显式差距](FINITE_SPREAD.md)，不限到达的情况仍未定 |
| **PROVED · 手证与代数核算** | LSM 的确定性最优比严格超过 1.804101，限定追加方式的单锚博弈的精确值 1.792511658875336… 更小 | [逐日插入和两种布局](../scheduling/patient.md) · [五种正批重超过 1.8](../scheduling/compact_prefix.md) · [分日插入](../scheduling/prelude.md) · [保留幸存键](../scheduling/persistent.md) · [单锚博弈和七次方程](../scheduling/gate_lower.md) |
| **PROVED · 手证** | General 的随机和确定性最优比均至少为 2。输入可事先固定，已出现集合可维持恒价。即使每个非空批只插入一条记录也成立。依赖跨记录折扣 | [单记录构造](../scheduling/singleton_tree.md) · [多层隐藏选择](../scheduling/hidden_tree.md) · [逐笔核查](../scheduling/hidden_tree_check.json) |
| **PROVED · 手证与有理核算** | 单层隐藏选择使 General 随机比严格超过 1.312897，固定集合报价也适用，至多 17 个非空批次仍超过 1.30 | [隐藏子集](../scheduling/hidden_subset.md) · [分数核算](../scheduling/hidden_subset_check.json) |
| **PROVED · 手证与有理核算** | LSM 随机最优比至少为 $1/c$，其中 $2(1-c)e^c=1$ 且 $0<c<1$。仅一种正权和零价后继，严格超过 1.30201713 | [随机等待与晋级](../scheduling/survival_tree.md) · [有理复算](../scheduling/survival_tree_check.json) |
| **PROVED · 手证** | 若总费至多为比较者写费的 $\alpha$ 倍加读费的 $\beta$ 倍，General 必须有 $\alpha\ge 2$，LSM 必须有 $\alpha\ge 2-\beta+\beta e^{-1/\beta}$。限定分组等待类有渐近匹配策略 | [分开计费](../scheduling/separate_costs.md) |
| **PROVED · 手证** | 限分组等待的 LSM 随机最优比在分离参数 $F$ 增大时趋于 $1/c$，误差至多 $2/F+1/(F-1)$。不需要分组标记 | [策略](../scheduling/survival_policy.md) · [逐帧核查](../scheduling/survival_policy_check.json) |
| **PROVED · 手证与有理核算** | LSM 与 General 在事先固定的输入上，同时活跃的正键至多三个，随机期望比严格超过 1.2867。每键至多两版。两种正权仍超过 1.2859，至多 33 个非空批次仍超过 1.28 | [轮流替换](../scheduling/rolling_anchor_lower.md) · [每轮至多两批](../scheduling/anchor_lower.md) · [两种正权](../scheduling/binary_anchor_lower.md) · [四种正权](../scheduling/asymmetric_anchor_lower.md) · [延迟后覆盖](../scheduling/delayed_anchor_lower.md) |
| **PROVED · 手证** | 前缀折扣使 General 确定性最优比严格超过 1.81595。可取每批至多三条新记录且报价包含单调，或已出现集合报价恒定且每键至多两版 | [逐键计算](../scheduling/prefix_price.md) · [单记录仍超过 1.81](../scheduling/single_prefix.md) · [分日插入与折扣](../scheduling/prelude.md) · [幸存的折扣键](../scheduling/surviving_discount.md) · [按时机调整的折扣](../scheduling/branch_discount.md) · [联合折扣及独立有理证书](../scheduling/discount_lower.md) · [恒定价表](../scheduling/discount_static.md)。都使用跨键联合折扣，未计入 LSM |
| **PROVED · 手证** | LSM 和 General 的确定性最优比均严格超过 1.79214。最多 421 个非空批，每键至多两个版本。放宽批数有[严格超过 1.7925 的下界](../scheduling/branch_lower.md) | [覆盖对手与有理证书](../scheduling/carry_lower.md)。用到覆盖，未将这个改进计入固定权 |
| **OPEN** | 一般固定权的最小确定性竞争比位于 $(1.7906,3]$。LSM 在精确报价和逐帧整数观测下目前上界为 $3.27$。随机化能否改善最好的确定性常数也未定 | 下界可选无重复键且不过期。调参最小化某组证明系数不能推出所有算法的最优性 |

## 硬容量，仅计建造，预先固定输入

| 状态 | 范围 | 核验 |
|---|---|---|
| **DISPROVED** | $O(\min\{k,\log^*m\})$ 竞争比。预先固定长度、正整数权、单条插入时，随机算法也达不到 | [有限分组下界](SHORT_LOWER.md)、[投影与费用](HostPath.lean) |
| **PROVED · 手证** | 容量 $k$ 同时对任意 $h\le k$ 有确定性 $4(k+1)/(k-h+1)$ 界。包括降权与定义 1.2 LSM | [资源增强](AUGMENTATION.md)、[收费引理](../real/OverflowBound.lean) |
| **PROVED · 手证** | 固定权无记忆随机算法，预先固定的输入，期望不超过 $k$ 倍 | [证明](MEMORYLESS.md)、[一步期望](../real/PivotDrift.lean) |
| **PROVED · 手证** | 从 $d$ 件到 $d+1$ 件时，离线重写费至少减少 $1/(\binom{d+1}{2}-1+(35-\sqrt5)/20)$ 的比例，常数最优 | [证明和紧例](SPARE_SLOT.md)、[构造](../sim/spare_slot.py) |
| **PROVED · 手证** | 正批次重量比 $W$ 固定时确定性最优值恰为 $k$，随机最优值为 $\ln k+\ln\ln k+o(1)$。无零重非空批另有确定性 $2W$ | [等正重下界](EQUAL_POSITIVE.md)、[切换证明](BOUNDED_RATIO.md)、[最大写入次数](PASCAL.md) |
| **PROVED · 手证** | 允许零重非空批时，每个固定 $W$ 和充分大的 $k$ 都有 $P_k(W)=d_k$，包括 $k\ge128,\ W\le1024$ 以及[$k\ge4096,\ W\le e^{k/512}$](EXPONENTIAL_SPREAD.md)。对充分大 $k$，扩展至 [$W\le(\ln k)^{bk}$（任意固定 $b>0$）](MULTILEVEL.md)，甚至允许 [$b=\ln\ln\ln k-64$](GROWING_SPREAD.md)。另有[正批两两分离的精确值](SEPARATION_LINEAR.md)。任意权比的精确值未定 | [精确等式及范围](LARGE_SPREAD.md) |
| **PROVED · 手证** | 固定权 $k=2$ 最优随机竞争比 $e/(e-1)$。下界允许在线任意覆盖。上界用新批与最近的若干件合并 | [一般下界](K_LOWER.md)、[算法与分数更新](K_UPPER.md) |
| **PROVED · 手证** | $k\ge 2$ 均有严格小于 $k$ 的期望界，[子调用重量上限](HARD_BUDGET.md)给出 $\ln k+(1+o(1))\ln k/\ln\ln k$，与下界 $\ln k+\ln\ln k+o(1)$ 的主项相同 | [来源与范围](LITERATURE.md)、[逐层精确积分](../sim/check_hard_budget.py) |
| **PROVED · 手证** | 固定权 $k=3$ 最优随机竞争比 $d_3=d_2/(1-\exp(-d_2))$，$d_2=e/(e-1)$。只许单条零或单位重到达时仍然相同 | [三件精确上界](THREE_SLOTS.md)、[等正重下界](EQUAL_POSITIVE.md) |
| **PROVED · 手证** | 固定权四件的最优随机竞争比为 $d_4$。允许零重非空批时，对正批重量比加限制不改变此值 | [四件证明](FOUR_SLOTS.md)、[有限核算](../sim/check_four_slots.py) |
| **PROVED · 手证** | 固定权五件的最优随机竞争比为 $d_5$，允许零重非空批时也由正批全等重的下界达到 | [五件证明](FIVE_SLOTS.md)、[有理计算](../sim/five_inequalities.py) |
| **PROVED · 手证** | 固定权六件精确值 $d_6$，包含零重非空批，允许任意重叠离线覆盖 | [六件证明](SIX_SLOTS.md)、[子层区间](../sim/curve_inequalities.py)与[主层区间](../sim/six_inequalities.py) |
| **PROVED · 手证与整数证书** | 固定权七件精确值 $d_7$，不限制正批重量比，保留零重非空批 | [七件证明](SEVEN_SLOTS.md)、[子层证明](SEVEN_ENVELOPES.md)、[整数计算](../sim/seven_certificate/seven_certificate.cpp)与[算法核验](../sim/check_seven_slots.py) |
| **OPEN** | 一般 $k\ge8$ 的最优随机竞争比、对逐版本降权和文件内去重的同阶推广 | 模型的容量逐路径保证。期望不针对能观察随机选择后再发输入的对手 |

## 限制改变了什么

| 状态 | 具体结论 | 证据 |
|---|---|---|
| **PROVED · 手证** | 每帧全扫描，任意动态键区间、范围重叠深度 $d$ 的最坏竞争损失为 $\Theta(\min\{r:\binom{d+r}d>m\})$ | [上界与采样下界](RANGE_DEPTH.md)，比较方不限制深度 |
| **PROVED · 手证** | 禁止空批新建时，即便写入步可重叠，任何确定性或对预先固定输入的随机算法也要付至少 $\tfrac12\log_2m$ 倍。严格 newest-first 有匹配首项的上界 | [定理 1 至 3](../bounds/README.md) |
| **DISPROVED** | 在定义 1.6 的严格 newest-first 下达到 $O(\log^*m)$。降权或论文 LSM 离线总存在最优 newest-first 解 | [相同权输入及三版本反例](../bounds/README.md) |
| **PROVED · 手证** | 允许空步，固定加性最轻优先有确定性 6 竞争。普通模型的在线方按完整旧件归并已足够得到 3，离线可拆分、重叠、任意多路 | [两种最轻前缀定义](../decline/lightest/PROOF.md)、[整件不变量](../formal/TrimWhole.lean) |
| **PROVED · 手证** | 限定一次物化至多 $k\ge2$ 个输入，允许多步内操作且计全部中间写，相对一般覆盖的紧阶为 $\Theta(1+\log_k m)$ | [限扇入](LIMITS.md) |
| **PROVED · 部分 Lean** | 固定权，非空批总重为正整数且至多 $B$。任意常数竞争要求下最坏峰值搬运的最优阶为 $\Theta(B(1+\log_{B+1}m))$。上界一次归并可有 $B+1$ 个源，逐行收合并源读、输出和逐件探测 | [时间窗和排程](INCREMENTAL.md)、[下界](../real/PeakTraffic.lean) |
| **PROVED · 部分 Lean** | 每步至多 $B$ 行覆盖或墓碑，常驻目录、逐行寻址。增量 44 倍，分段版 69 倍且线性空间。$B=1$ 时最坏搬运阶紧 | [按版本发布](BUCKETS.md)、[合并与回收](../sim/bucket_lsm.py)、[分段](../sim/phased.py) |
| **PROVED · 手证** | 固定 $c\ge8$，固定权 $c$ 竞争所需的最坏峰值文件数为 $\Theta_c(m^{1/\lfloor c\rfloor})$。较小常数仍有下界 | [文件数与竞争常数](CAPS.md) |
| **PROVED · 手证** | 已知当步非负查询需求时，允许零需求的版本有 5 倍上界。固定分区与分区内单独比较需要可加费用 | [不同读写强度与按键分区](LIMITS.md)、[稀疏执行](STREAM.md) |
| **DISPROVED** | 多件简单攒够租金就全并的若干规则，或重复绕过大件的几种规则均不具一般常数保证 | [自动缩减](../sim/logs/failures.json)、[推广反例](../sim/PROOFS.md) |
| **CONJECTURE** | 早期两阶段预排的记账能否成立 | [尚缺的一步](STACK.md)。主结果独立于该尝试 |

## 扩展定价、外存与设备

| 状态 | 具体结论 | 证据 |
|---|---|---|
| **PROVED · 手证** | General 最佳比至多为只撤销后缀的 LSM 最佳比的四倍，任意 LSM 夹在中间。确定性和对固定输入的期望比分别成立 | [双向路径转换](../decline/general/STACK_TAGS.md) |
| **PROVED · 手证** | 大写 General 允许非加性集合费。次可加且随时间不涨、提供全价表时[小于 8.463144](../decline/general/THIN.md)。满足 R1–R3 时同一上界只需 $O(m\log(m+1))$ 次精确区间询价。若要求任意前缀询价不超过 $1777m$，另有 11.997 上界 | [独立推导与审查](../decline/INDEX.md) |
| **PROVED · 手证** | R1–R3 下只询完整批次的连续区间，带有限误差也能小于 12。支持空步重建，空步不调用询价 | [区间算法](INTERVAL.md) |
| **PROVED · Lean** | 标准块费向上取整，可设最低一块。每件一次冷探测。仅计写出与探测为 4 倍，含合并输入为 7 倍。一般整数块费 $z\le b(z)\le z+1$ 下分别为 5 和 $(11+\sqrt{17})/2$ | [整块证明](FILE_COUNT.md)、[任务](../real/BatchDisk.lean) |
| **PROVED · 手证** | 按当前键责任划分精确求解一般重叠覆盖。同步固定槽位手证 7 倍，开稀疏回收为 $23/3$ | [离线算法](OWNERS.md)、[页实验](PAGED.md) |
| **PROVED · 部分 Lean** | 内存命中免费，允许付费重排与额外副本。每页 $b$ 槽时存在随机化期望下界 $b/56$，即使给在线方常数倍额外内存 | [明确模型](LAYOUT.md)、[请求累加](../real/FreeTrace.lean) |
| **PROVED · Lean** | 每个非空批都刷新此前所有键时，另一当前版本控制器在指定整块收费下恰为 1 竞争，包括单键更新 | [模型限制](PHYSICAL.md)、[形式证明](../real/CurrentIO.lean) |
| **CONDITIONAL** | Go 原型的同步写、恢复、并发、分块流式归并及资源控制以明确的文件系统、单进程、时钟和参数为前提。实测冷热隔离减少特定负载的写量，空间与尾延迟可能恶化 | [原型设计](../engine/README.md)、[指标与数据](../evaluation/RESULTS.md) |
| **OPEN** | 指定缓存、路由和受限外存结构的最优性。有限内存与延迟约束下实际调度的最优折中。超过主机物理内存和长时隔离设备的稳态性能 | [操作边界](LIMITS.md)、[交接](../HANDOFF.md) |

各目录内较早的常数是相应算法的独立界。阅读时以本页和[主证明](BALANCE.md)为总索引。不同观察权限、控制器、读写口径和比较类不能互换。
