# MinSum-Lab

**[HotaruMinazuki](https://github.com/HotaruMinazuki)** · [研究快照 v2.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v2.0.0) · [首个核验版本 v1.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v1.0.0) · [引用与权利声明](NOTICE.md) · [CITATION.cff](CITATION.cff)

[原论文九问逐项对照](research/SECTION_51.md) · [Open 7 最优比](research/OPEN7.md) · [项目四项任务](research/PROGRESS.md) · [English guide](README.en.md) · [主证明](research/BALANCE.md) · [结论与边界](research/STATUS.md) · [Lean 复核](formal/README.md) · [运行指南](REPRODUCING.md) · [KV 实测](evaluation/RESULTS.md) · [RocksDB 选文件](picking/README.md)

**在线算法不预知终点，仍能在每个前缀取得常数竞争比。** 对 [Mathieu、Rajaraman、Young、Yousefi 定义 1.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=4) 的一般 Min-Sum Dynamization，这里给出一个确定性算法和 Lean 4 证明。固定权时

$$
\mathrm{Build}_{A}(\sigma)+\mathrm{Read}_{A}(\sigma)
\le 3 \cdot \mathrm{OPT}(\sigma).
$$

起点为空，**没有加法项**。允许任意非负实权、任意大小的批、零权记录和任意长纯读区间。比较方能预知全部未来、拆分、重叠、保留冗余副本、同时新建多个组件，并能在纯读期间重组。该结论回答了[作者稿第 5.1 节](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23)中的常数存在性问题。**OPEN**　最小可能的竞争常数仍未确定。项目未经外部同行评议，[检索记录](research/LITERATURE.md)不构成优先权证明。

## 哪些费用计入保证

| 状态 | 模型及观察条件 | 确定性上界 | 核验入口 |
|---|---|---:|---|
| **PROVED · Lean** | 固定权。精确分数到达时只读一次，或对实价重复给出有限精度近似 | 3 | [FractionThree](real/FractionThree.lean)、[MeterExact](real/MeterExact.lean) |
| **PROVED · 手证** | 逐版本非增权和 LSM，含只覆盖当前头的对手 | $327/100=3.27$ | [未完预留及联合转交](scheduling/couple.md)、[逐帧整数报价](scheduling/check_measured_couple.py)、[长轨迹精确离线对照](scheduling/scan_opt.md) |
| **PROVED · 手证** | 逐版本非增权和 LSM 的早期转交规则 | $(5+\sqrt5)/2$ | [精确价转交](scheduling/relay.md)、[有限精度转交](scheduling/measured_relay.md)、[有理数复核](scheduling/check_relay.py) |
| **PROVED · Lean** | 逐版本非增权。也适用于文件内按键只计最新版本的论文 LSM | $2+\sqrt{3}$ | [MeterStream](real/MeterStream.lean) |
| **PROVED · Lean** | 对手只须覆盖全局最新版本。当前墓碑仍需表示，允许过期降价 | $2+\sqrt{3}$ | [MeterDisk](real/MeterDisk.lean) |
| **PROVED · Lean** | 每件一次冷探测，载荷向上取整，可设最低一块。离线免付合并源读取 | 输出与探测 4，含合并源 7 | [取整证明](research/FILE_COUNT.md)、[文件任务](real/BatchDisk.lean) |
| **PROVED · Lean** | 对任意整数块费 $z\le b(z)\le z+1$，另选参数 | 输出与探测 5，含合并源 $(11+\sqrt{17})/2$ | [宽泛块费](real/FilePhysical.lean) |
| **PROVED · 手证** | 当步公布查询费，允许零查询的纯写阶段 | 5 | [变读价与分区](research/LIMITS.md) |

各行是预先选定模型后的保证。固定权与允许未来变价的算法有不同的内部价格。冷探测要求载荷 $z$ 的写块数介于 $z$ 和 $z+1$。真实缓存、路由、WAL、CPU 和尾延迟没有包含在该比值内。大写 **General** 允许非加性集合费用。[确定性上界小于 8.463144](decline/general/THIN.md)（手证）。完整精确价表只需 R1、R3。论文 R1–R3 下只问连续区间，共 $O(m\log(m+1))$ 次，$m$ 是非空批数，空步零次。允许[区间报价有 $2^{-17}$ 的绝对误差](decline/general/THIN.md)。[其他询价模型](decline/INDEX.md)另列。[只删除后缀的 LSM 归约](decline/general/STACK_TAGS.md)证明，General 最佳比至多是该受限 LSM 最佳比的 4 倍。确定性和固定输入随机化分别成立。

## 不能一口气写完一个大文件时

* [固定权的逐步归并](research/INCREMENTAL.md)允许每帧到达至多 $B$ 个整数重量单位并执行一次查询。新批先写，旧件在合并期间一直可查。每个输入读、输出写和未完工的拷贝都计费。给出的确定性算法至多 49 倍，最坏单步搬运达到 $\Theta(B(1+\log_{B+1}m))$ 的最优阶。$B=1$ 时每次只并两件。
* [覆盖写、墓碑和增量回收](research/BUCKETS.md)把当前版本按责任移交，允许较晚的任务先完成。按行寻址并常驻键目录时，两个算法分别为 44 倍和 69 倍，后者同时限制元数据与载荷为线性空间。单行更新的搬运峰值达到紧阶。
* 这些是**手证与部分 Lean 核验**。[复制器](sim/incremental.py)和[按键调度器](sim/bucket_lsm.py)执行逐行搬运，实验包含中途终止。数据单位和比较方见各自的证明。上述数字不能与同步整页定理直接比较。

## 页存储、离线最优和外存下界

[每键一个任务的 Go 原型](paged/README.md)直接读写 4 KiB 页。[离线求解器](research/OWNERS.md)按当前键的责任划分求精确最优，允许文件重叠。在六组同步更新的 1,024 次查询中，普通模式用了 10,165 页，打开稀疏回收后为 11,544 页，离线最优为 7,987 页。回收把峰值从 100 页降至 87 页。该原型只验证同步数据路径。

**PROVED · 计数部分有 Lean 证明**　若内存命中免费且离线可付费按未来访问顺序重排，对于每页 $b$ 个四字槽、给在线方常数倍额外内存的一族字典实例，随机化的最坏期望竞争比至少为 $b/56$。见[模型与下界](research/LAYOUT.md)和[排序与连接的逐阶段计费](layout/README.md)。该模型和每件一探测不同。

**动态分区。** 每帧全扫描，键区间最多重叠 $d$ 层，可任意重划边界和保留旧副本。相对不限重叠的比较方，[最坏损失的紧阶](research/RANGE_DEPTH.md)是满足 $\binom{d+r}{d}>m$ 的最小 $r$。点查询要单独分析。

## 最多保留 k 件，只计建造费用时

[论文 §5.1 逐条对照](research/SECTION_51.md)列出本项目 6 项书面回答、1 项外部已有答案和 2 项部分进展。第 1 问的答案是否定的，第 2、4 问的答案是肯定的。下列均有手证和精确的小规模核验，部分引理有 Lean 证明。

* [第 1 问的长度下界](research/SHORT_LOWER.md)（[English](research/SHORT_LOWER.en.md)）排除 $O(\min\{k,\log^*m\})$。每次只插一条正整数重量的记录，提前公布总长度，对预先固定输入的随机算法仍有 $\ln k+\ln\ln k-o(1)$ 下界，且 $\ln m=O(k^7\ln k)$。
* [资源增强](research/AUGMENTATION.md)只在计划超限时走内部时钟，同一个确定性算法同时对每个 $h\le k$ 给出 $4(k+1)/(k-h+1)$ 倍。对手可以任意重叠。固定权、降权及定义 1.2 LSM 都适用。
* [无记忆随机算法](research/MEMORYLESS.md)只读取无序的当前覆盖及新批。按重量逆比抽取文件，再向前合并，期望不超过 $k$ 倍。这里为固定权和预先固定的输入。
* [正批次重量比有界](research/BOUNDED_RATIO.md)时，若允许零重非空批，[确定性最优值恰为 $k$，随机最优值为 $\ln k+\ln\ln k+o(1)$](research/EQUAL_POSITIVE.md)。[有界权比下的精确等式](research/LARGE_SPREAD.md)对每个固定有限 $W$ 和充分大的 $k$ 给出随机最优值 $d_k$，明确覆盖 $k\ge128, W\le1024$，并已[扩展到 $k\ge4096, W\le e^{k/512}$](research/EXPONENTIAL_SPREAD.md)。对充分大的 $k$，进一步覆盖 [$W\le(\ln k)^{bk}$（任意固定 $b>0$）](research/MULTILEVEL.md)，甚至允许 [$b=\ln\ln\ln k-64$](research/GROWING_SPREAD.md)。另一个方向允许整体权比无上限，若[正批两两分离至少 $1+(e^{d_{k-1}}-1)/d_{k-1}$ 倍](research/SEPARATION_LINEAR.md)，随机最优值同为 $d_k$。若所有非空批均为正重，则有确定性 $2W$ 上界。另有[最大写入次数逐前缀最优](research/PASCAL.md)的排程，后者的目标与建造费总和不同。

**PROVED · 手证**　在 [v1.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/releases/tag/v1.0.0) 之后的研究中，固定权、输入预先确定的随机算法在 $k=2$ 时有精确最优比 $e/(e-1)$。在 [$k=3$ 时](research/THREE_SLOTS.md)，精确值为 $d_3=d_2/(1-\exp(-d_2))\approx1.99133141637$。[四件](research/FOUR_SLOTS.md)、[五件](research/FIVE_SLOTS.md)和[六件](research/SIX_SLOTS.md)的精确值分别为 $d_4\approx2.30615247270$、$d_5\approx2.56137817749$ 和 $d_6\approx2.77565386561$。[七件](research/SEVEN_SLOTS.md)用真实重写事件和整数证书得到精确值 $d_7\approx2.96009350865$。允许零重非空批时，这些值与正批重量比无关。允许离线和在线双方使用任意重叠覆盖。一般 $k$ 的[下界](research/K_LOWER.md)为 $\ln k+\ln\ln k+o(1)$，[子调用重量上限](research/HARD_BUDGET.md)给出上界 $\ln k+(1+o(1))\ln k/\ln\ln k$。两者主项相同，因此最佳随机比为 $(1+o(1))\ln k$。次项仍有差距。另有[每个 $k>1$ 都优于 $k$ 的有限参数](research/K_UPPER.md)。这一问题不收读取费，与上表分开。推导沿用[SciDis 手稿](research/LITERATURE.md)的非负点对分解和随机平移。[逐层期望检查](sim/check_hard_budget.py)可复现，未作端到端形式化。

另有[多一个位置的离线精确节省界](research/SPARE_SLOT.md)。从 $d$ 件增加到 $d+1$ 件，最优重写费至少节省 $1/(\binom{d+1}{2}-1+(35-\sqrt5)/20)$ 的比例。该比例不含所有批次的首次写入。

回到读写总费，对手若在在线全并前最多给两批，则最优确定性常数恰为 $1+1/\sqrt2$。对[同一受限对手](scheduling/two_arrivals.md)，若正批等重，最优比严格降到 [17/11](research/EQUAL_WAIT.md)。若允许[每轮第三批](research/THREE_EQUAL.md)，等正重最优比严格提高到 1.648101285…，仍比[三批任意权重的精确值 1.753269722…](scheduling/three_prices.md)小。允许四批给出[超过 1.7754 的下界](scheduling/burst_lower.md)，适用于不限制到达的固定权、LSM 和 General。[允许连续插入单条记录](scheduling/fixed_prefix.md)把固定权下界提高到严格超过 1.7906。若允许每键再写一个零价版本，LSM 和 General 的[确定性下界进一步超过 1.79214](scheduling/carry_lower.md)，每批至多两个新正价键。放宽批数可得[严格超过 1.7925，正批总重比小于 6.31](scheduling/branch_lower.md)。[限定追加时机的单锚博弈](scheduling/gate_lower.md)给出精确值 1.792511658875336…。[持续保留同一批键](scheduling/persistent.md)使普通 LSM 的确定性下界严格超过 1.7925188。[把开头拆成逐日插入](scheduling/prelude.md)使普通 LSM 下界严格超过 1.80409，[保留两种离线布局](scheduling/patient.md)后严格超过 1.804101，仅用[五种正批重](scheduling/compact_prefix.md)也能超过 1.8。General 的确定性下界用[每批至多两条记录即可达到 2](scheduling/hidden_tree.md)，限制每批仅一条新记录也[严格超过 1.81](scheduling/single_prefix.md)，另有[已出现集合报价不变的版本](scheduling/discount_static.md)。九次以内的等重插入给出的约 1.648101285 下界也适用于任意到达。在每轮一至三批的各个博弈中，[每个固定的有限正批重比都有严格收益](research/FINITE_SPREAD.md)，算法无须预知这个比值。[四至六批的等重下界](research/EQUAL_BURSTS.md)表明第四次到达严格提高等重最优比。最多十二条等重记录就能迫使确定性比超过 1.6503。每轮上限为四、五、六批时，[等正重上界分别为 1.75、1.76、1.775](research/EQUAL_TREE.md)，均严格低于四批任意权重的下界。另见[批重比的连续性和收敛界](research/SPREAD.md)、[LSM 与 General 最优比的等价输入类](research/NORMAL_FORMS.md)。

对于随机策略，存在[事先固定的有限输入](scheduling/frontier_lower.md)，使期望读写总费严格超过离线最优的 1.2647 倍。限制为至多 1,025 条正权记录时仍可严格超过 1.263，[至多 321 条](scheduling/hazard_lower.md)时严格超过 1.255。每批一条，允许纯查询。对允许覆盖的 LSM 和 General，[轮流替换旧键](scheduling/rolling_anchor_lower.md)可使随机下界严格超过 1.2867。限两种正权仍超过 1.2859，限 33 个非空批次则超过 1.28。放开活跃键数，只用[一种正权和零价覆盖](scheduling/survival_tree.md)就使 LSM 的随机下界严格超过 1.30201713。对[分组等待输入](scheduling/survival_policy.md)，这一构造的极限下界有匹配的随机策略。General 的[随机下界也至少为 2](scheduling/hidden_tree.md)，允许已出现集合报价恒定。只给 17 个非空批次也能[严格超过 1.30](scheduling/hidden_subset.md)。

[固定记录数的最优比](research/FINITE_ACTIONS.md)允许价格和时间无上限。确定性 LSM 的值可精确表示为代数数，General 和随机情形可按给定精度计算。只限制非空批数时，[LSM](research/BATCH_SIZE.md) 和 [General](research/GENERAL_PRODUCTS.md) 都能按给定精度计算，每个批次的大小可以无界。若全量写价上限已知，[不限批数也可逼近最优值](research/FULL_PRICE.md)。

[全量写价不超过约 5.95853 次单件读取](research/FIVE_FRAMES.md)时，LSM 和 General 已有确定性最优比的精确公式。全量写价不超过 2 时，两个模型的[随机最优比](research/RANDOM_TWO.md)也已确定。若每次非空到达后仍需付费的旧记录至多来自一个历史批次，LSM 的[确定性与随机精确值](research/ONE_COHORT.md)不需要限价。去掉以上限制后，[LSM](research/RANDOM_RESTART.md) 和 [General](research/GENERAL_PRODUCTS.md) 仍能构造任意逼近最优值的随机策略，一般最优常数仍然开放。

## 为什么一次读费不会被重复花掉

把版本的重量分成单位，为每次重写安排服务时刻。若一个单位还没有到自己的服务时刻，后续合并必须保留这项预约。合并不因文件换名就让这笔钱重新可用。降价只截短服务段，不把删掉的格子立即填回去。

分析把离线文件的每次连续存续看作一列。对线上发出的每张凭据，选一个覆盖它的离线列，根据列开始时间向建造位置或读取位置收费。预约顺序保证同一位置最多使用一次。两份势能账分别控制写加读和单独的写。首个非空查询留出的余额支付所有后续取整误差。完整规则、并列时的选择、前缀因果和误差求和见[阈值调度与证明](research/BALANCE.md)。

## 先跑一个能检查最优值的例子

从仓库根目录运行 Python 3.11 或更高版本。以下例子里 `None` 是空批次，`0` 是必须覆盖的真实记录。

~~~python
from sim import KV, run, optimum
from sim.measured import Measured

xs = [1, 4, None, None, 2, 0, None]
algo = run(xs, Measured(fixed=True))
print(algo.build, algo.read, algo.cost, optimum(xs).cost)  # 10 14 24 20

lsm = [KV("x", 10, expires=3), KV("y", 10), KV("z", 1)]
print(run(lsm, Measured(), lift=True).cost, optimum(lsm).cost)  # 27 26
~~~

完整 Git 克隆可直接运行以下命令。若用 ZIP，请省去 `--history`。

~~~powershell
python -B verify.py --history
~~~

该命令核对[证明档案](formal/full.json)与源文件、运行模拟器测试，并从原始结果复核实验表格。要用 Lean 内核重新检查每条声明，请按[复现指南](REPRODUCING.md)准备 Lean 4.19.0 和固定版本的 mathlib4。

## 实际 KV 系统

[RocksDB 自动选文件实验](picking/engine/README.md)在固定上游提交上比较八条路径。自适应规则在另留的 20 条合成输入上合计少写 14.68%，其中 6 条多写。[相对参照策略的精确保证](picking/GUARD.md)限于稳定区间固定费用，不能直接作为真实 SST 字节上限。[逐步字节预算版](picking/engine/BYTES.md)在 24 条新输入上合计少写 18.97%，其中 2 条多写。5% 上限依赖各版本的价格区间与可行选件条件。

[Go 原型](engine/README.md)提供 WAL、批写、TTL、点查、范围和前缀扫描、并发访问、崩溃恢复与可取消的分块归并。[回放客户端](bench/README.md)在同一二进制内接入 RocksDB、Pebble 和 LMDB。共保留 577 次引擎运行、另 18 次补做归并，其中 222 次为共用 Go 客户端的主对照。

**CONDITIONAL · 有限实测**　热点轮换时，延迟重写策略每秒约 5,412 条命令，RocksDB 约 5,138，Pebble 约 4,520。三次运行的范围重叠。原型的分配空间约为活数据的 1.59 倍，RocksDB 约为 1.03 倍。原型批写 P99.9 约 18.9 毫秒，RocksDB 约 6.8 毫秒。更长的混合回放中原型写放大更高。见[完整表格及限制](evaluation/RESULTS.md)。

**OPEN**　异步、限扇入的 Go 策略没有继承上表的竞争证明。设备实验超过了单进程工作集目标，仍未超过整机内存。跨硬件的长期稳态、掉电可靠性与全外存动态最优性仍待验证。

## 继续检查

* [结论分级](research/STATUS.md)列出[超过 1.7906 的固定权确定性下界](scheduling/fixed_prefix.md)、随机算法下界、限制归并的代价与未解问题。
* [23 条研究路线](research/ROUTES.md)记录了不变量、失败条件、反例和不同方法的适用范围。
* [精确模拟器](sim/README.md)含重叠覆盖穷举、动态规划、已有基线、自动对抗搜索和缩减器。
* [受限归并](bounds/README.md)解释为什么禁止空批重建会产生对数级损失。[资源界](research/CAPS.md)讨论同时在场的文件数。
* [研究交接](HANDOFF.md)列出进一步复审与工程实验，保留早期候选的失败原因。
