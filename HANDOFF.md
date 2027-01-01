# 研究交接与独立复核

[进度总览](research/PROGRESS.md) · [整块上界](research/FILE_COUNT.md) · [离线求解器](research/OWNERS.md) · [页存储原型](paged/README.md) · [外存边界](research/LAYOUT.md)

本版把结论分为全称定理、附加假设下的推导和有限测试。总表见[研究状态](research/STATUS.md)。核心目标中的一般 Min-Sum 常数存在性已经有证明。求出最小常数、证明生产存储引擎在真实设备上的普遍优势、解决任意外存结构的动态最优性都仍为 **OPEN**。

## 可复核的起点

1. 核对[原始覆盖定义](credit/RawInput.lean)和[相邻帧比较](credit/Trajectory.lean)。允许离线重叠、保留副本及纯读重建，从空覆盖起算。脚本的输入编码、量词和费用解释见[Lean 说明](formal/README.md)。
2. 对照[阈值算法](research/BALANCE.md)和 [MeterExact](real/MeterExact.lean)。先看同一单位是否被重复收费，再看任意重叠列上每个读位置是否只用一次，最后看舍入误差。调度器没有提前得到最终网格。固定权的末态势能抵消出生费，降权时不再使用这笔抵扣。
3. 对 LSM 单独检查补入同键前史的方向、保持件是否冻结，以及比较路径是否可扔掉旧版本。[真实输入任务](real/BatchDisk.lean)还需检查读源退出时的旧块数，不能按已经降价的当前载荷补记。
4. [复现指南](REPRODUCING.md)区分离线哈希、从源码重新跑内核、跨语言逐帧对照和真实数据库运行。可从[单元测试](sim/test_sim.py)、[原始反例](sim/logs/failures.json)与[强比较方 DP](sim/resident.py)独立重做小输入。
5. [工程对照](evaluation/RESULTS.md)以主循环墙钟吞吐和操作分位数为两种独立指标。补做归并时必须从同一次运行结束的数据库副本开始。只在清算前的写字节上取得优势不足以证明减少了总工作量。

## RocksDB 文件选择

[独立键区间](picking/README.md)须先核算命中时上层改写与末尾下沉。执行 `python -B picking/check_stable.py`、`python -B -m picking.check_flow`、`python -B -m picking.check_replay`。第三项还原了真实引擎的选择和计数，独立验证以记录条数作价格的离线解。查看实测时一并检查均匀输入的回退与自动 MOR 的控制组。

## 论文问题的复核顺序

请按[§5.1 九问](research/SECTION_51.md)区分本项目手证、端到端形式化、局部引理和外部结果。复查[短输入下界](research/SHORT_LOWER.md)时，应区分每组只付一次的主记录重写、组内每件各自支付的附加旧重，以及固定末尾补零后的同一公开长度。复查[资源增强](research/AUGMENTATION.md)时，先在虚拟时钟任意中止点核对列容量，再证明终止。复查[无记忆策略](research/MEMORYLESS.md)时，列分配应在抽签前固定，已抽枢轴随后被吸收也必须记账。[批次重量比](research/BOUNDED_RATIO.md)只对正批约束，零批必须保留。[等正重下界](research/EQUAL_POSITIVE.md)要分别核对全触及之前的投影、购买后的临时文件、最后一个单位到达时的槽数和组首预付。[三件精确最优比](research/THREE_SLOTS.md)的关键是同帧点对按左端降序处理，父层从子层节省中只提一次最大值，势只统计到最后一笔正跨越分配。核对[任意批重四件证明](research/FOUR_SLOTS.md)时，式 (7) 替换式 (4)，两笔不能相加。终点是跨越总量首次达到归一化容量的位置。核对[五件证明](research/FIVE_SLOTS.md)时，式 (1) 在平移抽样前取期望，式 (6) 用有理多项式的整段界。[六件证明](research/SIX_SLOTS.md)先核中间层的两种候选进度，再查零次与一次重写的损失分摊。两组有理证书可由 `python -B -m sim.check_six_slots` 单独复算。[七件证明](research/SEVEN_SLOTS.md)先用区间证书验证子层，再对切点两侧按实际重写时刻分配势降。重跑时要同时运行 Python 子层证书与 C++ 主层证书，详见七件证明 §8.1。核验[容量差](research/SPARE_SLOT.md)时，顶层连续段固定保留一种颜色，退出该段的分配必须避开该颜色。复查 [17/11](research/EQUAL_WAIT.md)时，第一批正记录的额外写只从第二次正到达开始计。复查[最优比输入化简](research/NORMAL_FORMS.md)时，代表的选取必须独立于虚拟路径，到期前后的正价副本必须同比降权。以上测试可用 `python -B verify.py --history --incremental --hard` 运行。

复核[降权转交](scheduling/relay.md)时，先区分实发和名义服务，再核对转交时的基准件读费仍独立保留，最后只在正常结算时累计名义段。另行执行 `python -B scheduling/check_relay.py`。

核对[活键转换](decline/general/STACK_TAGS.md)时，活标签按最早的原批归给辅助栈件，新键只有一次出生和至多一次删除。已沿用的物理文件不能随责任改变。

[等重三批的精确值](research/THREE_EQUAL.md)用 `python -B -m sim.check_three_equal` 检查。第六个正批后需要区分全局离线栈路径中正批是否已经在一件上。

复查[第三批到来时的两条旧界](research/THREE_WAIT.md)，下界要保留两种继续方式的共同等待时长，上界的分区要在所有角点选择同一种方案。执行 `python -B -m sim.check_three_wait`。

复查[随机下界 1.255](scheduling/hazard_lower.md)时，先按上轮最大件核对末帧两件的全部情况，再看截断时间的读取积分和两个势函数的符号。运行 `python -B scheduling/hazard_check.py`。

复核 [General 的 9.51988 上界](decline/general/LAZY.md)时，分开检查逻辑暂存包与实际物化文件。空步能增加实物件数。验证每个被撤普通块只付外来写入或预约损失中的一笔。执行 `python -B -m decline.general.check_lazy` 和 `python -B -m decline.general.audit_lazy 2800`。

复核 [General 的 10.1016 上界](decline/general/ABSORB.md)时，先按式 (2) 区分是否合入边界文件。合入时使用原截止约束，外留时冻结待付额直到兑现或取消。区间版按整个块的最早责任批取旧后缀，实际建造见证可以覆盖额外记录。执行 `python -B -m decline.general.check_absorb`。

复核 [General 的前缀扫描](decline/general/PREFIX.md)时，先检查临时包在接管后立即释放，再检查独立休眠池的接管顺序。对同一价格块的连续两次发放，跨辅助栈写入时按筛查后的活单位计费，否则用上一轮真实执行的读区间。执行 `python -B -m decline.general.check_prefix`。

核验[大容量随机精确值](research/LARGE_SPREAD.md)时，注意切点末笔截断及重新计算的进度。移交点投影必须按后段新增文件的次数选旧记录。执行 `python -B sim/check_range128.py`。核验[等重四至六批](research/EQUAL_BURSTS.md)时，区分立即结算与等待分支的净差，执行 `python -B sim/check_equal_bursts.py`。

## 增量模型的独立复核

[固定权构造](research/INCREMENTAL.md)的关键检查是同一批数据能否落入两个事件的同等级组前缀、合并堆首次读取是否计费、窗口临界时是否允许后继提前使用未完工的前驱。[覆盖写构造](research/BUCKETS.md)允许乱序完成，关键是按版本筛掉过时槽，回收必须保留原逻辑编号。常驻键目录和可分散存放的行是该构造的实际假设。两个实现的前缀检查可运行 python -B verify.py --incremental。

## 归档的核验口径

[完整报告](formal/full.json)的源文件校验包含全部 325 个模块，重放器另列摘要。Lean 4.19.0 内核重新接受 11,847 条安全逻辑声明，含 7,369 条定理，重复声明为 0。5,657 条仅供编译器的声明另计。1,356 份公理报告只涉及 propext、Classical.choice、Quot.sound 或其子集。另有三个[单独编译的局部引理模块](formal/README.md)未计入本次重放。统计对象是声明，不是研究问题数量。

| 对照路径 | 帧数 | 核对重点 |
|---|---:|---|
| 截止调度 | 120,287 | 参考算法与压缩调度的文件集合 |
| LSM 投射 | 14,121 | 版本、过期、删除、冻结与重叠 |
| 有限精度及堆 | 36,780 | 加性及物理帧分别计入，允许端点误差 |
| 固定权分数 | 20,579 | 分母、长级联、前缀截断及 OPT |
| 降权阈值 | 5,402 | 过时价格扰动、权重截短及一般覆盖 DP |
| 当前头物理任务 | 2,143 | 读源、旧块、复用、报价与头覆盖比较方 |
| 宽泛整数块费 | 2,190 | 按出生块数核对读源和整页写出 |
| 标准块费 | 2,169 | 向上取整与最低一块，核对 3、4、7 三项费用上界 |
| 合计 | 203,671 | 同一输入经过不同实现或前缀可以产生多帧 |

引擎实验保留 577 次独立运行和 18 次额外清偿的结果。存档只含合成负载的参数、代码、报告及核验记录。大型数据库、生成的原始 trace、第三方依赖和构建产物按命令再生。实际墙钟测量不能按位重放。

## 下一批有判别力的工作

* **OPEN · 最优常数。** [超过 1.7754 的一般下界](scheduling/burst_lower.md)对所有确定性策略有效。进一步做多种终止时刻的加权输入分布，要允许算法在空批中任意重建。仅给某个调度器找坏例不能提高一般下界。随机化结果需明确对手和期望对象。
* **OPEN · 快速执行。** 近零费下逐格激活可能极慢。优先验证何时可用一次算术跳步替代连续无输出事件，尤其是并列唤醒和价格变化边界。早期 5 倍堆的复杂度结果不能充当阈值版的运行时间证明。
* **OPEN · 块模型。** 先固定每文件探测、归并输入读、输出块和目录更新的价格。再让比较方与算法使用相同的缓存容量和换入换出规则。必须在同一计费口径下证明，不能从每件一次探测跳到任意键路由。
* **OPEN · 引擎。** 在隔离设备上用多种种子交错执行同组配置，增加超过主机内存的活数据，分别测冷启动、持续更新、归并停止后债务、长尾和多客户负载。保留所有失败、退出原因和代价。当前热点策略应先处理重开后的点读退化和写批 P99.9。
* **CONJECTURE · 早期路线。** [两阶段预排](research/STACK.md)的起点计费仍有缺口。其他负面结果见[路线对照](research/ROUTES.md)。主证明不依赖这段推导。

新增声明应明确是 Lean 入口、手工证明、受限假设还是有限观察。保留可失败的核验器和完整比较口径，避免以更弱的对手替代原模型。
