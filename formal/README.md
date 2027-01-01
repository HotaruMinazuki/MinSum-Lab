# 在 Lean 4 中复核竞争界

**PROVED**　[阈值算法与推导](../research/BALANCE.md)给出原始固定权 **3**、降权与文件内去重 LSM **$2+\sqrt3$**、计入取整及合并输入的标准取整冷探测模型 **7**。这三项都有只处理有限精度报价的确定性实现。各模式采用不同的内部写费乘数，统一按未缩放的真实成本比较。这里的数字是上界，最优常数仍为 **OPEN**。

[BatchDisk.billed](../real/BatchDisk.lean) 用同一计划给出写出 3、写出加探测 4、再加合并输入 7。证明见[单批取整](../research/FILE_COUNT.md)。[FilePhysical](../real/FilePhysical.lean) 处理宽泛整数块费。[PrunePool.transition](PrunePool.lean) 验证只保留正价格版本时的清理与根升格。[FreeTrace.permutation](../real/FreeTrace.lean) 核对自由布局模型在固定随机币下的无放回计数。外存算法与机器模型的对应、离线排序构造和 Go 文件系统实现没有做端到端形式化。

**PROVED**　原始固定权问题的确定性上界已经降到 **3**。任意非负实数的存在定理为 [Ticket.Threshold.RealPrice.deterministic](../real/ThresholdReal.lean)。对任意非负有理数，[Ticket.Threshold.FractionThree.stream](../real/FractionThree.lean) 直接比较单遍可执行程序的真实费用。对只有有限精度近似的实数，出生时只询价一次可得 $3+3/d$ 倍，$d$ 为任意正整数。请先看[四种输入接口](../research/THREE.md)。

**PROVED**　另一套有堆工作量保证的 5 倍算法，其[主定理](../real/MainResult.lean) 的标识是 **Ticket.MinSum.deterministic_five**。量词次序是先选一个前缀因果策略，再给输入、模式、真价及任意覆盖对手。该策略输出合法，任意有限输入的建造费与读费之和至多为该对手的 5 倍，不加常数。允许空批、零价、任意有限批大小、任意非负实数初值和逐版本降权，也包括组件内部按键保留最新版本的 LSM 模式。成本更强或不同的手工结论要看各自的证明状态。

## 硬容量的局部引理

[分组下界](../research/SHORT_LOWER.md)有三组局部证明。下表三个补充模块位于 `research/`，分别通过了单模块编译，未纳入 [325 模块重放存档](full.json)。它们的依赖顺序是先 `real/Pivot`，再 `TwoHost`，最后 `HostPath` 和 `ShortBound`。

| 文件 | 结论 | 与通用下界的接口 |
|---|---|---|
| [TwoHost](../research/TwoHost.lean) | 两条指定记录携带旧物、保覆盖、件数不增、相邻帧新建费至多增至原来的 $1+\varepsilon$ 倍 | 代码中的 B 是旧主件**除主记录外**的材料。应用时需由组内几何比例限制额外重量 |
| [HostPath](../research/HostPath.lean) | 整条路径的映射费用，任意重叠族的投影保覆盖、投影费用不增、空像至少释放一个槽 | 子调用第一次重写前拥有一件投影为空的旧主件 |
| [ShortBound](../research/ShortBound.lean) | 组内残留重量递推、无主记录方案计价、截断几何停时的一步下界、购买与租用的误差、从有限分布取出坏输入 | 输入分布的构造、独立性、条件化、定长填充、误差渐近分析仍为手证 |


[无记忆算法](../research/MEMORYLESS.md)的 [Pivot](../real/Pivot.lean) 处理秩、吸收循环、区间唯一性与逆重抽样，[PivotDrift](../real/PivotDrift.lean) 处理每列平均收费、带条件的一步不等式和求和。[资源增强](../research/AUGMENTATION.md)的 [OverflowBound](../real/OverflowBound.lean) 核对时钟求和、服务亏损、有限前缀时长和一般及固定权系数。

把任意集合覆盖路径解释成这些引理的分块、责任区间和列，证明程序满足这些条件，以及随机历史的条件期望，均由手证给出。这里没有完整形式化两个算法，也没有形式化二项式排程或有界批重的随机切换。没有使用模拟结果代替缺失的 Lean 前提。

## 增量归并的核验边界

[固定权峰值](../research/INCREMENTAL.md)和[覆盖写的部分移交](../research/BUCKETS.md)以手证连接算法与下列已核验引理。这些引理不构成两个 Python 调度器的端到端 Lean 精化证明。

| 代码 | 核验的内容 | 依赖的输入事实 |
|---|---|---|
| [WindowMass](../real/WindowMass.lean) | 继承基座与前缀的凭据区间，按旧服务位置和新出生行计数，窗口 $18Bq$ | 为每个标称单位指定唯一出生位置，旧凭据满足服务分离 |
| [LaneEDF](../real/LaneEDF.lean) | 任意有限前缀中，单向传输按最早截止优先处理、区间容量充足时均按时完成 | 每个未完成的到期候选前均已用足更早或相同优先级的预算 |
| [LaneLoad](../real/LaneLoad.lean) | 等级组内的区间需求算式和 $480kG$ 预算，连接 EDF | 手证给出源前缀与时间分段的局部见证 |
| [StageBill](../real/StageBill.lean) | 延期读费求和，递归减半，49、44、69 及参数界 | 虚拟发行量、每项费用和实际任务间的对应由手证给出 |
| [StageQueue](StageQueue.lean) | 回收队列势能、累计复制、剩余窗口均摊 | 每次撤销的已复制数不大于被清除的失效槽数 |
| [Publication](../real/Publication.lean) | 嵌套支撑下责任整体切换、旧任务跳过、失效投影和探测差 | 版本身份固定，祖先编号更大，发布前重新查当前版本 |
| [WeightedWords](../real/WeightedWords.lean)、[BiasedCost](../real/BiasedCost.lean)、[PeakTraffic](../real/PeakTraffic.lean) | 从任意两两分离的出现模式推出纯整数峰值下界 | 从不可变文件出现段抽取模式，逐次发布费付清 |

整数形式中取 $L=\lfloor\log_2m\rfloor\ge2$，$D=16\lceil c\rceil B$，$r=\lceil\log_2(2D)\rceil$。模式的真位合计 $A$ 是到达前件数之和，假位合计 $J$ 是含到达行的出现段总数。比较路径给出 $4A\le DmL$ 时，[peak](../real/PeakTraffic.lean) 推出 $BL\le4r$ 倍单步峰值。模式中真位有 $2D-1$ 种编码，假位一种。随机算法对固定输入时只对 [uncertainty](../real/PeakTraffic.lean) 的线性不等式取期望，再用期望查询预算；不假设每条路径都满足期望预算。

## 如何读定理

1. [RawInput](../credit/RawInput.lean) 中的 valid 仅要求把输入批次拼起来后版本 ID 无重复。arrived 取到当前步为止的批。ID 是自然数，有限输入总能重新编号。Covers 要求同样的步数、各文件集合和各版本集合内无重复、并集恰为已到版本。**文件相互之间没有不交要求**。对手还可保留无用副本或空集。每个文件按成员相等判同，见 [Trajectory](../credit/Trajectory.lean) 中的 Same、Seen、New。
2. [Approx](../real/Approx.lean) 定义非负、逐版本非增、真实计价和文件内的最新版本收费。p 表示每个版本在当前的物理费，覆盖写在 LSM 模式下由最新版本筛选处理。模式 none 为加性，some k 为 LSM。键与时间戳均有限可编号。[Versions](Versions.lean) 的 Ordered 只比较同键版本，允许同批中版本按非时间戳顺序列出。显式删除是新版本，到期是原版本降到墓碑费，允许不同长度。
3. [MainResult](../real/MainResult.lean) 的 Online 比较两条长度可以不同的输入。仅当相同前缀上的版本、模式、已见键与时间戳、当时可见价格相同时，要求前缀输出完全相同。无须未来价格相同。该定义中通过实数向下取整取得确定的合法观测。策略存在定理使用数学实数。实际运行的控制器只处理自然数。
4. [Precision](../real/Precision.lean)、[Effective](../real/Effective.lean) 和 [Algorithm](../real/Algorithm.lean) 证明更强的输入接口。对从零计数的步 $i$ 和到达总量 $N_i$，取严格大于 $10(N_i+1)(i+1)(i+2)$ 的最小二次幂 $D_i$。每个已到版本只需给任意满足 $|z-D_i p|\le1$ 的自然数，端点误差也允许。误差可前后摆动。response_causal 以实际所见报价为前缀条件。可计算实数只需要有限位近似。对未提供近似方式的数学实数，此处没有声称能在计算机中直接读出其数值。
5. [QuickResult](../real/QuickResult.lean) 的 Ticket.Dyadic.Quick.five_real 将实数竞争保证应用到用左偏堆并直接遍历堆输出的程序。[HeapViewCausal](../credit/HeapViewCausal.lean) 证明该顺序也前缀因果。不同实现允许文件排列不同，比较差集及计费不变。

## 证明链

| 核验位置 | 结论 |
|---|---|
| [Trim](Trim.lean)、[TrimPack](TrimPack.lean)、[TrimWrite](TrimWrite.lean)、[TrimSlack](TrimSlack.lean)、[TrimRounded](TrimRounded.lean) | 降权时截短服务、分别控制总费与写费、首个非空查询保留一单位余量，允许任意重叠对手 |
| [TrimQuote](TrimQuote.lean)、[MeterExact](../real/MeterExact.lean)、[MeterResident](../real/MeterResident.lean) | 有限报价，真实费用，固定权 3 倍、降权与 LSM $2+\sqrt3$ 倍，允许对手只保留当前版本 |
| [TrimStream](TrimStream.lean)、[TrimDevice](TrimDevice.lean)、[MeterStream](../real/MeterStream.lean) | 用连续段跳跃、先升格再截短、逐行更新的可执行单步程序。入口 Pieces.causal、fixed_three、effective、resident |
| [TrimRoute](TrimRoute.lean)、[TrimPhysical](TrimPhysical.lean)、[TrimCausal](TrimCausal.lean)、[MeterDisk](../real/MeterDisk.lean)、[MeterFast](../real/MeterFast.lean) | 整件传递、清除全旧件，按实际合并任务核算。Heads.causal、verified、nine、headed 证明只读当前报价的动作因果、有合法来源、冷探测 原参数 9 倍 |
| [TSCDriver](../scheduling/TSCDriver.lean)、[FractionThree](../real/FractionThree.lean) | [压缩的截止扫描](../scheduling/threshold_full.md)支持任意逐项分母、零权、升格和空白事件跳跃，固定权 3 倍 |
| [QuoteGrid](QuoteGrid.lean)、[OneQuote](../real/OneQuote.lean) | 每条版本出生时一次有误差的整数报价，$d A\le 3(d\,\mathrm{cost}(C)+R_C)$ |
| [IntactScan](IntactScan.lean)、[IntactPath](IntactPath.lean)、[Nine](../real/Nine.lean) | 固定权，整件至少 1 块。单遍调度保持整件，按实际选择的旧件原写入块数计合并读，单次观测 9 倍。另证按所有退出件计费的上界 |
| [CurrentPrefix](CurrentPrefix.lean)、[Resident](Resident.lean)、[CurrentIO](../real/CurrentIO.lean)、[PhysicalPayload](../real/PhysicalPayload.lean) | 只对当前键版本观测，逐步给出物化任务。放宽比较路径后仍有 5、11、完全刷新时 1 的[物理计费保证](../research/PHYSICAL.md) |
| [GuardTotal](../credit/GuardTotal.lean)、[GuardMetadata](../credit/GuardMetadata.lean) | 修剪后 3K 件、K 池、K 有价编号。统一网格下正当前报价的费用证明 |
| [Column](Column.lean)、[Tickets](Tickets.lean)、[Five](Five.lean) | 按比较文件的连续存活期，给票据安排无冲突的建造或查询位置 |
| [Machine](Machine.lean) 至 [Tick](Tick.lean)、[Grid](Grid.lean)、[Run](Run.lean)、[Theorem](Theorem.lean) | 实际事件更新、交接、不变量、逐步覆盖和成本。对输入本身证明所需不变量 |
| [LSM](LSM.lean)、[Freeze](Freeze.lean)、[LSMCost](LSMCost.lean) | 逐键降权、按文件出生时冻结的逆向投射，任意真实比较路径与输出计价 |
| [Fractional](../credit/Fractional.lean)、[LSMStream](LSMStream.lean) | 有理行逐步扩充分母，不靠最后一步才能知道的公分母运行 |
| [Compact](Compact.lean)、[RealFive](../real/RealFive.lean) | 另一路经典选择的实数存在性证明，不作为可执行版本 |
| [Margin](Margin.lean)、[Fuse](Fuse.lean)、[Compress](Compress.lean)、[RoundGrid](RoundGrid.lean)、[Dyadic](Dyadic.lean) | 同时新建的比较列合收误差。非空宇宙至少一次读的余量支付全部舍入误差，详见[实权推导](../research/REAL.md) |
| [Split](Split.lean)、[Coordinate](../real/Coordinate.lean) | 格点分别控制写费与读费。带噪实数报价下读数至多为比较方总费加 $1/5$，故不超过其任意整数上界 |
| [Blocks](../real/Blocks.lean)、[QuickResult](../real/QuickResult.lean) | 每次新建先求整文件费 $z$，再付 $\lceil z\rceil$ 或 $\max(1,\lceil z\rceil)$ 块，读仍每件 1。双方用相同规则，6 倍纯乘法。更一般整数块费在 $[z,z+h]$ 时为 $5+h$ 倍 |
| [Timed](../credit/Timed.lean)、[Work](../credit/Work.lean)、[HeapMeter](../credit/HeapMeter.lean)、[HeapTraceLive](../credit/HeapTraceLive.lean) | 流式跳跃后控制轮数至多 $8T+14m$，双非空堆合并至多 $2m$，堆键比较至多 $4m\lfloor\log_2(2m+1)\rfloor$。$T$ 为步数，$m$ 为非空批数，不含大整数位成本、报价、表项及遍历输出 |
| [WholeResult](../credit/WholeResult.lean)、[WholeRouted](../credit/WholeRouted.lean) | 虚拟整件、整批，物理载荷的单一去向，已消失载荷不能复活，新件来源可重构 |
| [Reclaim](Reclaim.lean)、[Latest](Latest.lean)、[Reclaimed](../real/Reclaimed.lean) | 移除已无当前版本的旧件，保持覆盖、建造清单、因果性与 5 和 6 倍界 |
| [Batches](Batches.lean)、[Optimal](../real/Optimal.lean)、[IoOptimal](../real/IoOptimal.lean) | 件数至多为仍持有当前版本的批数。完全刷新时实权、整块、按实际贡献选源的合并输入计费下均恰好最优 |
| [Retirement](../credit/Retirement.lean)、[InputIO](../real/InputIO.lean)、[RouteIO](../real/RouteIO.lean) | 按旧文件出生块数读合并源，11 倍，含[单一代表](../credit/WholeRepresentative.lean)选源和[在线计划](../credit/ShadowController.lean) |
| [HeapTraceGrid](../credit/HeapTraceGrid.lean) | Trace.controller 对符合规范的控制步骤联合核验堆调用、键比较和精度提升的控制路径代价 |
| [OracleScreen](OracleScreen.lean)、[OracleLedger](OracleLedger.lean) | 大写 General 集合价格的检验与局部不等式。twelve 有明确的总账假设。该文件没有证明控制器在所有输入上满足这个假设 |

逐项整数格的证明和有限精度上界针对同一种读费时钟。实数扩展未把精确程序中的每个事件与任意浮点实现等同。合并输入块的结论只适用[指定冷探测模型](../research/EXTERNAL.md)。目录和元数据的设备开销、缓存、WAL、并发恢复与 P99 时延均不由上述定理控制。

## 从干净目录重放

准备 Python 3.11 或更新版本、Git、Lean **4.19.0** 及其配套 Lake。以下命令在本仓库根目录运行。若使用 elan，先安装 leanprover/lean4:v4.19.0。可用 --lean 参数指定实际 lean 可执行文件，lake 应在同目录。不要用其他版本编译的 .olean 混跑。

~~~sh
lean --version
python -B formal/check.py --short --jobs 3 --threshold 12 --measured 12 --heads 10 --random 12 --lsm 10 --dyadic 10
~~~

这条快速检查使用 Lean 自带 Std，只覆盖自然数及有理数核心、有限观测程序和配套引理。**实数及块费结论必须使用下列完整命令**。将 mathlib4 放在仓库之外的单独目录。示例以相邻目录为准，需要网络安装依赖和下载二进制缓存。Windows 推荐短路径。

~~~sh
git -c core.autocrlf=false -c core.longpaths=true clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git ../mathlib419
cd ../mathlib419
git rev-parse HEAD
lake exe cache get Mathlib/Data/Real/Sqrt.lean Mathlib/Data/Real/Archimedean.lean Mathlib/Algebra/Order/Floor/Semiring.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/NormNum.lean Mathlib/Tactic/Ring.lean
cd ../MinSum-Lab
python -B formal/check.py --all-local --replay --jobs 3 --threshold 1200 --measured 1200 --heads 500 --mathlib ../mathlib419 --random 1800 --lsm 1200 --dyadic 1600 --output checked.json
~~~

固定的 [mathlib4 提交](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) 由检查脚本核对。依赖版本应遵循该检出的 lake-manifest.json。脚本用 lake env 读取 LEAN_PATH，不自动更新已有依赖。请使用可信的工具链及依赖检出。缓存和已安装依赖属于信任边界。

* 校验器把清单里的源码复制到空临时目录，统一 LF，按导入关系编译，每个 Lean 子进程使用 -j1。--jobs 只改变可并行的进程数。校验器拒绝编译失败、警告和未完成项。绝大多数辅助模块仅使用 Std。--all-local 还纳入消融方案、示例及局部代数引理，目录名见 [check.py](check.py)。成功编译这些辅助材料不改变主定理的范围。
* 收集 #print axioms 报告并强制核查指定入口存在，允许的依赖只有 propext、Classical.choice 和 Quot.sound 或其子集。额外的 [ReplayProofs](ReplayProofs.lean) 对每个模块启动独立进程，只预装它的直接导入及传递依赖，将本模块安全逻辑声明重新交给 [Lean 内核重放接口](https://lean-lang.org/doc/api/Lean/Replay.html)。拒绝本地逻辑公理、直接依赖 sorryAx 及被预装的目标声明。此处复用 Lean 4.19.0 内核，未使用第二种内核实现。编译器生成的 unsafe、partial 运行时代码只单列计数。
* 复查既有存档时请用当前的 `verify.py`，它会核对[运行开始和结束时的两份检查脚本](REPORT_SOURCE.md)。
* 读 [full.json](full.json) 时区分 modules 的文件数、replay.total 的安全声明与定理数、axioms 的报告数和动态测试的帧数。它们都不等于已解决的问题数。跨平台版本字符串可不同。优先比对源码指纹、定理名、公理集与输出摘要。
* [ThresholdRunner](ThresholdRunner.lean) 以有理数输入运行单遍 3 倍程序。[check_three.py](check_three.py) 另用 Python 进行集合、费用和离线最优对照。报告中的 threshold 是这组数据，换分母和截断输入也分别计入。
* [TrimRunner](TrimRunner.lean) 和 [HeadsRunner](HeadsRunner.lean) 分别配合 [check_measured](check_measured.py) 和 [check_heads](check_heads.py) 运行。前者核对真实费用和离线最优，后者检查下发的物理任务、当前报价数、复用、旧件读取与出生块数。使用零作为禁止询价的哨兵时，HeadsRunner 的有效报价必须加一传入。
* [Runner](Runner.lean)、[LSMRunner](LSMRunner.lean)、[PrecisionRunner](../credit/PrecisionRunner.lean)、[HeapRunner](../credit/HeapRunner.lean) 对照 Python 的版本集合和物理投射。跨语言比较是有限差分测试。它不能将 Lean 的普遍命题自动转移给 Python、Go、解释器、编译器或操作系统。
