# 在 RocksDB 自动归并中比较文件选择规则

**CONDITIONAL · 真实库，小型同步实验。** 固定上游 [4735ecb1](https://github.com/meta/rocksdb/tree/4735ecb1bdcc26c037cca6ecd0107a07caa5017a)。本次在引擎内部改选候选文件的顺序。研究窗口中 L0、L1 都由实际引擎自动触发和归并，末尾另作手动清算。同一输入用不同路径分别建新库。含一次运行的原始计数和回放检查器，未对上游提交改动。

在没有参与策略设计的 20 条输入上，自适应规则合计少写 **14.68%**，其中 10 条改善、4 条持平、6 条多写。它在四条移动热点上都少写了 47% 以上，在四条均匀输入上都多写了。仅按 [GUARD.md](../GUARD.md) 精确最坏保证运行的规则干预极少，合计只少写 0.11%。这些数字不足以推荐更改默认值。

[后续字节预算实验](BYTES.md)在新一批 24 条合成输入中核对每一次支付，并加入真实执行的离线选件表。旧面板在后续试验中只用于校准。

## 1　操作边界与计量

[试验驱动](driver.cc)用单写者、单列族、三层、无压缩、无 TTL、关闭动态层容量，L0 触发数为 1。L2 每个键区间初始一件，区间互不相交。键 11 字节，值 1,024 字节。每步覆盖一个区间最前面的 4 条记录，立即刷盘并等待后台完成。L1 字节门槛为 $5240k+2600$。每步直接查文件列表，核实区间、边界、L2 一对一、L0 无残留，L1 保留数符合上限，超限时恰有一次选择。末尾把剩下的 L1 逐区间清到 L2，再核实无余债。初始、清算前、清算后及关闭重开后均逐键 Get 和顺序扫描验证全部数据。

* 写量为窗口中的 FLUSH_WRITE_BYTES 与 COMPACT_WRITE_BYTES 之和，后者含末尾清算。初始建库、WAL 另列。每批输入 $4(11+1024)=4140$ 逻辑字节。报告的写放大只对这一口径。没有测 SSD 物理写入、耐久、断电安全或线上吞吐。
* 归并读为 COMPACT_READ_BYTES。每步更新时间覆盖写入、刷盘和等待，排除事后的布局检查和最后清算。取同组每个策略所有批次的合并样本，以向上取整的秩算分位数。每输入各策略一次，主机活动、缓存和调度未隔离。这些时间只为排查异常，不能证明有时延收益。
* 每个库只在上一步后台工作完成后继续。因此只能报告每步结束时的活 SST 总大小及 L1 大小，缺少归并过程内空间峰值，也未施加持续积压。两组各策略的最大步末活 SST 总量分别为 924,540 和 1,494,394 字节。所有运行 STALL_MICROS 增量为零。
* 37 条输入、296 个库、38,120 个更新批、18,416 次超限选择。上游版与实验版关闭新规则后，逐次选择和窗口总写量在每条输入上相同。同一输入各路径的建库、WAL 总数相同，刷盘写入总量差最多 7 字节，直接使用各自计数。

## 2　同一引擎里的八条路径

[生成脚本](prepare.py)从指定提交的原始源码生成一个额外编译单元。原树和静态库不改。两个程序都链接此库，实验版在链接时提供额外的层级选择单元。[插入点](https://github.com/meta/rocksdb/blob/4735ecb1bdcc26c037cca6ecd0107a07caa5017a/db/compaction/compaction_picker_level.cc)在试选循环之前，只有 L1 到 L2、优先级为 MOR 且从首项开始扫描时才尝试改序。后续的原始合法性检查仍在。[rank.h](rank.h)另外核对件数、正在归并和标记、补偿大小、一对一重叠及区间包含。实验要求每个超限点恰好命中选择器一次且拒绝数为零，逐步核对真实留下的文件。测试不允许把拒绝当作新算法选中的结果。

| 代号 | 实际行为 |
|---|---|
| stock | 原始上游 kMinOverlappingRatio |
| control | 实验程序，规则关闭，使用原始 MOR |
| rr | 原始上游 kRoundRobin |
| refined | [Wei 等，EDBT 2025，算法 1](https://openproceedings.org/2025/conf/edbt/paper-114.pdf) 的 RefinedMOR。使用未取整的比值，阈值 5% |
| clock | [稳定区间进度法](../STABLE.md)，按本次候选的 L1 文件大小估计 $f=h$，L2 文件大小估计 $c$。进度随 SST 编号走，重写后清零。变化的估值不满足固定费用定理 |
| bias | 同 clock，按进度选择时让默认候选以双倍速度推进。仅作经验对照 |
| guard | [单参照最优速率](../GUARD.md)式 (3)，以区间记录数计，参照系数 $9/8$ |
| adapt | [回退规则](../GUARD.md)式 (7)，同一参照及系数，提案来自历史上清算载荷费最低的模拟策略 |

最后两条在 [payload.h](payload.h) 中实现，使用已知初始区间条数和每批当前更新的区间号。驱动每次只通知这一个区间，归并选择仍在引擎内完成。取 $f=h=4$，$c$ 为 L2 该区间记录数。参照始终淘汰最小 $c$，并列时取较小区间号。本次 37 条输入中，这一参照的选择与实际 stock 逐步一致。一般配置的动态分数未必有此性质。

adapt 模拟四条路径，依次为静态参照、简单循环游标、最近 16 步的加权频次、最久未更新。加权频次淘汰 $(c_i-4)(1+\text{最近出现次数})$ 最小者。游标从上次淘汰位置的下一个区间开始，与实际 kRoundRobin 的扩展逻辑有别。算入本次请求后选清算载荷费最小的路径，按上述顺序打破平局。优先从这条路径没保留的区间中淘汰，随后按 $c_i$ 和区间号排序，实际还要通过参照费用检查。没有读取以后出现的键、离线最优或未来归并结果。

[独立分数回放](advisor.py)重算 guard 和 adapt 的每次实际选择。两组中 guard 的最大清算前缀载荷比分别为 $585/566$ 和 $1$，adapt 分别为 $172/153$ 和 $113/102$，均不超过 $9/8$。adapt 两组分别否决了 132 和 90 个提案。检查器还用[费用流](../OFFLINE.md)逐条求最小载荷费，确认所有路径费用均不低于它。C++ 的 guard 使用长双精度浮点，样本内每次选择均与精确分数一致。**这不保证任意输入浮点无误，也不把 12.5% 的载荷上限转成实际 SST 字节上限。**

## 3　分组结果

先收集 17 条开发输入，包括[此前的八条回放](../README.md)及 8 个区间、3 个槽、每条 128 批的 9 条新输入。先跑前六种规则，再在相同输入上加后两种。随后固定策略，在新的 12 区间、5 槽、160 批和 4 个独立布局种子上各跑 5 种模式。每个区间初始有 64 至 160 条记录。每次运行开始前用固定种子打乱同组策略顺序，顺序可从文件行序恢复。原始开发记录见[前六种规则](original.jsonl)和[后两种规则](added.jsonl)，新增检验输入见[全部八种规则](holdout.jsonl)。

合计变化用组内总字节相除。负号为少写。三项计数依次为少写、相同、多写的输入条数。

| 规则 | 开发组写字节 | 相对 stock | 条数 | 新输入写字节 | 相对 stock | 条数 |
|---|---:|---:|---:|---:|---:|---:|
| stock | 95,476,540 | 0 | 0/17/0 | 199,692,568 | 0 | 0/20/0 |
| control | 95,476,540 | 0 | 0/17/0 | 199,692,568 | 0 | 0/20/0 |
| rr | 77,964,730 | −18.34% | 9/0/8 | 216,577,291 | +8.46% | 8/0/12 |
| refined | 94,998,508 | −0.50% | 1/16/0 | 199,692,568 | 0 | 0/20/0 |
| clock | 72,253,821 | −24.32% | 9/2/6 | 214,338,335 | +7.33% | 9/0/11 |
| bias | 74,505,692 | −21.96% | 10/3/4 | 214,736,836 | +7.53% | 10/0/10 |
| guard | 93,753,107 | −1.81% | 3/12/2 | 199,478,713 | −0.11% | 1/19/0 |
| adapt | 71,537,065 | −25.07% | 9/5/3 | 170,381,921 | −14.68% | 10/4/6 |

| 新输入模式，每类四条 | clock 合计变化 | adapt 合计变化 | adapt 单条范围 |
|---|---:|---:|---:|
| 全区间均匀随机 | +13.60% | +2.96% | +1.05% 至 +6.38% |
| 固定非均匀权重随机 | −11.47% | −14.92% | −27.09% 至 +4.40% |
| 每 40 步移动五区间热点 | −55.82% | −53.92% | −58.62% 至 −47.11% |
| 四区间更新夹杂顺序扫描式写入 | −4.68% | −12.24% | −23.81% 至 +7.88% |
| 全区间轮转 | +80.97% | 0 | 0 至 0 |

新输入中 stock 和 adapt 的 SST 写放大分别为 15.07 和 12.86，归并读合计 192,039,860 和 163,332,871 字节。新输入每条路径的更新批 P99 / P99.9 如下，单位毫秒。

| stock | control | rr | refined | clock | bias | guard | adapt |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16.689 / 55.595 | 17.017 / 25.703 | 17.253 / 98.282 | 17.383 / 79.207 | 19.888 / 81.602 | 16.403 / 73.129 | 17.177 / 31.536 | 15.669 / 26.765 |

即使选择完全相同，stock 和 control 的 P99.9 也相差很大。此表不支持对时延排序。输入均为短的合成序列。压缩、跨文件覆盖、快照、并行归并、读写混合、稳态写入和实际盘寿命仍待研究。

## 4　复算和复跑

只复算归档无需安装 RocksDB。从本仓库根目录执行，Python 要启用断言。

~~~sh
python -B -m picking.engine.check
~~~

以下为 Windows x64、MSYS2 UCRT64 GCC 15.2、CMake 3.31.6、Ninja 1.11.1、Python 3.11 以上的复跑步骤。需要 git、tar、cmake、ninja、gcc、g++ 和对应的运行库在 PATH 中，在本仓库根目录用 PowerShell。另备一份含指定提交的上游 Git 仓库，以环境变量 ROCKSDB_GIT 给出其路径。代码从原始归档直接导出，避免工作副本的换行转换。使用一个新的空工作目录。

~~~powershell
$w = Join-Path (Get-Location) "pick-work"
if (Test-Path -LiteralPath $w) { throw "choose a new directory" }
New-Item -ItemType Directory -Path "$w/src" -Force | Out-Null
$rev = "4735ecb1bdcc26c037cca6ecd0107a07caa5017a"
git -C $env:ROCKSDB_GIT archive --format=tar --output="$w/source.tar" $rev
tar -xf "$w/source.tar" -C "$w/src"
python -B picking/engine/prepare.py "$w/src" "$w/lab"
$config = (Resolve-Path "$w/lab/setup.cmake").Path.Replace('\','/')
cmake -G Ninja -S "$w/src" -B "$w/build" -DCMAKE_BUILD_TYPE=Release '-DCMAKE_CXX_FLAGS_RELEASE=-O1 -DNDEBUG -g0' '-DCMAKE_C_FLAGS_RELEASE=-O1 -DNDEBUG -g0' -DPORTABLE=1 -DWITH_GFLAGS=OFF -DWITH_TESTS=OFF -DWITH_BENCHMARK_TOOLS=OFF -DWITH_CORE_TOOLS=OFF -DWITH_TOOLS=OFF -DWITH_EXAMPLES=OFF -DROCKSDB_BUILD_SHARED=OFF -DFAIL_ON_WARNINGS=OFF -DWITH_SNAPPY=OFF -DWITH_LZ4=OFF -DWITH_ZSTD=OFF -DWITH_ZLIB=OFF -DWITH_BZ2=OFF
cmake -S "$w/src" -B "$w/build" "-DCMAKE_PROJECT_INCLUDE=$config"
ninja -C "$w/build" -j2 pick_lab pick_stock
python -B -m picking.engine.run "$w/build" "$w/original.jsonl" --temp $w --suite original
python -B -m picking.engine.run "$w/build" "$w/added.jsonl" --temp $w --suite added
python -B -m picking.engine.run "$w/build" "$w/holdout.jsonl" --temp $w --suite holdout
python -B -m picking.engine.check $w
~~~

所有程序只用于一次一库、单写者、按批等待的隔离试验。运行器拒绝覆盖已有结果，驱动拒绝已有的数据库路径。临时库随进程运行结束清理。源码中没有改写原始库，也没有给通用多实例引擎提供并发状态管理。
