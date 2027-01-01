# 如何独立复现

按目的分开运行。离线审计只读已存档的资料。Lean 全量核验重新编译和逐声明重放。引擎测试创建临时库，原生对照会另外下载依赖并产生大量写入。命令在仓库根目录执行，要求 Python 3.11 或更高版本，不能启用 `-O`。历史校验需要完整 Git 历史。

## 1　几秒钟内检查离线档案

~~~powershell
git -c core.autocrlf=false clone https://github.com/HotaruMinazuki/MinSum-Lab.git
Set-Location MinSum-Lab
python -B verify.py --history
~~~

关于旧版 `formal/check.py` 的指纹差异，见[325 模块归档说明](formal/REPORT_SOURCE.md)。当前入口分别检查启动与结束时的脚本，原报告保留原样。

下载 ZIP 或浅克隆时去掉 `--history`。不需网络、第三方 Python 包、数据库、Lean 或 Go。[verify.py](verify.py) 逐个核对本地证明、重放器和检查脚本的 SHA-256，重新计算声明总数，检查入口和公理白名单，运行模拟器单元测试，再从原始回放报告重建统计。校验摘要与报告全在同一仓库，离线审计可发现档案不一致，无法独立证明 Lean 曾经运行过或测量的外部环境可信。

### 一次复核第 7 问的主要数值

~~~sh
python -B verify.py --open7
~~~

在普通离线审计之外，此选项依次运行 12 组仅依赖 Python 标准库的核查，覆盖[第 7 问](research/OPEN7.md)的 LSM 与 General 下界、分组等待策略、两批与全量价格公式、单旧批和有限博弈归约。任一脚本失败即停止。预期看到 `Open 7 checks passed (12 suites).` 和最后的 `Offline audit passed.`。这些是分数、有限分类与实现核对。手证中的通用推理仍须单独阅读，没有新增 Lean 编译或数据库压测。

可选的实数不等式检查需要安装 `z3-solver`，另行运行。

~~~sh
python -B -m sim.check_three_frame_z3
python -B -m sim.check_five_frame_z3
python -B -m sim.check_overlap_z3
~~~

### 单独复核确定性三批和四批下界

~~~powershell
python -B -m scheduling.burst_check
python -B -m scheduling.overwrite_check
python -B -m scheduling.carry_check
python -B -m scheduling.flat_check
python -B -m scheduling.branch_check
~~~

[两个分支均继续](scheduling/carry_lower.md)复算 30 行，得到 1.79214，另核对 377 个可继续的两件出口。见[新摘要](scheduling/carry_result.json)。

[两版覆盖下界](scheduling/overwrite_lower.md)复算 59 行，预期得到 1.7898、1,631 个行不等式、668 个延迟端点和 2,358 条离线见证。结果见[分数摘要](scheduling/overwrite_result.json)。

[固定权序段](scheduling/fixed_prefix.md)复算 27 行共 270 项。[随机覆盖下界](scheduling/delayed_anchor_lower.md)的四种构造分别核对 49,060、128,323、82,543 和 131,593 个投影覆盖条件。各自的整数与分数界写在同名 JSON 中。[轮流替换](scheduling/rolling_anchor_lower.md)另核对九组严格下界与 207,034 个投影覆盖条件，见[有理数复算结果](scheduling/rolling_anchor_check.json)。[General 隐藏子集](scheduling/hidden_subset.md)的七组证书及两种价表检查见[分数结果](scheduling/hidden_subset_check.json)。

[LSM 的单正权随机下界](scheduling/survival_tree.md)以有理数复算五组参数，枚举小例的等待时长，对照[两种更新、800 条在线执行](scheduling/survival_tree_check.json)。[分组等待的匹配策略](scheduling/survival_policy.md)核对 23,000 个门槛及 [779,833 个模拟帧](scheduling/survival_policy_check.json)。

[General 的下界 2](scheduling/hidden_tree.md)按文件与时刻核查写费和读费，并对照[616 条路径和六组参数](scheduling/hidden_tree_check.json)。大树仅用分数计算理论保证。[每批一条的扩展](scheduling/singleton_tree.md)另核对[共享记录、整列揭晓和读费拆分](scheduling/singleton_tree_check.json)。

[连续到达证明](scheduling/burst_lower.md)的两张整数表共 41 行。预期得到 1.75326 和 1.7754，分别最多 51 和 97 次正权插入。检查器只用标准库分数运算，显示小数时才转浮点。

### 任意批重每轮三批的最优比

~~~powershell
python -B -m scheduling.price_tail
python -B -m scheduling.price_regions
~~~

[精确值证明](scheduling/three_prices.md)的第一条命令只需标准库，检查从 0.001 开始的十二行下界。第二条需 `z3-solver`（复算使用 5.5.0.0），以有理线性算术搜索四组不可行区，预期全部输出 `empty`。两个命令均不运行 Lean。另可用 `python -B -m sim.check_three_prices` 核对适用于任意批重的控制器，检查 720 组截距和 1,797 条合法输入。

[任意有限批重比的严格收益](research/FINITE_SPREAD.md)的常数用 `python -B -m sim.check_finite_spread` 检查，四个导数的下界均大于 1.9。

### 单独复核预先固定输入的随机下界

~~~powershell
python -B scheduling/hazard_check.py
python -B scheduling/frontier_check.py
~~~

[随机下界的两张新表](scheduling/frontier_lower.md)分别有 23 和 38 个状态。用标准库验证全部积分、末势和有限净余量，再与[复算记录](scheduling/frontier_check.log)对照。[早期下界](scheduling/hazard_lower.md)的程序用有理数核对 [19 个状态](scheduling/hazard.json)，并枚举小规模覆盖及离线分块。预期输出见[核对记录](scheduling/hazard_check.log)。不需要运行浮点搜索。

### 单独复核精确报价的 LSM 转交规则

~~~powershell
python -B scheduling/check_relay.py
python -B scheduling/check_measured_relay.py
~~~

[有限精度转交](scheduling/measured_relay.md)检查每步整数观测的两个极端和离线最优费用。[转交手证](scheduling/relay.md)配套程序会重算降权前缀、比较列、重叠覆盖最优值、连续转交轨迹和 LSM 查询，并与 [relay.json](scheduling/relay.json) 对照。这个命令不调用 Lean，独立于历史核验。

[两件择一](scheduling/dual_owner.md)、[三次试算](scheduling/three_scans.md)、[退回预留](scheduling/reclaim.md)、[联合转交](scheduling/joint_seed.md)、[预留余额](scheduling/pledge.md)、[留件结算](scheduling/sidepay.md)、[允许再试](scheduling/recall.md)和[两件联合结算](scheduling/couple.md)用以下命令核对常数、分支和整数询价。最后一项对照[长轨迹的精确离线费用](scheduling/scan_opt.md)与八套在线算法，覆盖 823 个前缀。联合转交的两项人工状态检查单列，未主张它们能够由空流到达。

~~~sh
python -B scheduling/check_dual_owner.py
python -B scheduling/check_measured_dual_owner.py
python -B scheduling/check_three_scans.py
python -B scheduling/check_measured_three_scans.py
python -B scheduling/check_reclaim.py
python -B scheduling/check_measured_reclaim.py
python -B scheduling/check_joint_seed.py
python -B scheduling/check_measured_joint_seed.py
python -B scheduling/check_pledge.py
python -B scheduling/check_measured_pledge.py
python -B scheduling/check_sidepay.py
python -B scheduling/check_measured_sidepay.py
python -B scheduling/check_recall.py
python -B scheduling/check_measured_recall.py
python -B scheduling/check_couple.py
python -B scheduling/check_measured_couple.py
python -B scheduling/check_couple_transition.py
python -B -m scheduling.prelude_check
python -B -m scheduling.patient_check
python -B -m scheduling.prefix_price_check
python -B -m scheduling.fixed_prefix_check
python -B -m scheduling.compact_prefix_check
python -B -m scheduling.single_prefix_check
python -B -m scheduling.anchor_check
python -B -m scheduling.binary_anchor_check
python -B -m scheduling.asymmetric_anchor_check
python -B -m scheduling.delayed_anchor_check
python -B -m scheduling.rolling_anchor_check
python -B -m scheduling.survival_tree_check
python -B -m scheduling.survival_policy_check
python -B -m scheduling.hidden_subset_check
python -B -m scheduling.hidden_tree_check
python -B -m scheduling.singleton_tree_check
python -B -m scheduling.check_two_total
python -B scheduling/branch_discount_check.py
python -B -m scheduling.persistent_check
python -B -m scheduling.surviving_discount_check
python -B scheduling/check_scan_opt.py
~~~

### 单独复核 General 的完整价表和区间询价算法

~~~powershell
python -B -m decline.general.check_carry --thin
python -B -m decline.general.audit_lazy 2800 --thin
python -B -m decline.general.check_carry --salvage
python -B -m decline.general.audit_lazy 2800 --salvage
python -B -m decline.general.check_carry --restore
python -B -m decline.general.audit_lazy 2800 --restore
python -B -m decline.general.check_carry --marks
python -B -m decline.general.audit_lazy 2800 --marks
python -B -m decline.general.check_boundary
python -B -m decline.general.check_reserve
python -B -m decline.general.check_absorb
python -B -m decline.general.check_measured
python -B -m decline.general.check_prefix
python -B -m decline.general.check_stack_tags
~~~

[固定精度区间](decline/general/MEASURED.md)检查非单调报价、各后缀负载与实际建造费。[合入边界件](decline/general/ABSORB.md)检查两侧阈值、提前接管和[完整结果](decline/general/absorb.json)。[按未完成量扫描](decline/general/RESERVE.md)额外核对所有服务折点上的预留、边界文件待付额和提前接管轨迹，见[结果](decline/general/reserve.json)。[到期文件预算](decline/general/BOUNDARY.md)同时检查完整价表和连续区间接口，重算[有理数结果](decline/general/boundary.json)。[活键归约](decline/general/STACK_TAGS.md)核对从一般价格到 LSM 的在线映射和相反方向的离线费用。[前缀扫描](decline/general/PREFIX.md)逐笔核对任意覆盖路径上的建造和读取位置。脚本对比[精确结果](decline/general/prefix.json)，也会核对小型离线最优解和加速前后的费用。

## 2　从源文件重建证明

按[完整说明](formal/README.md)安装 Lean 4.19.0 和同版本 mathlib4，放到本仓库旁的 mathlib419。使用与原记录相同的样本数进行重放。所有本地 Lean 模块在空工作目录编译，mathlib 使用固定提交的预构建依赖。

~~~powershell
lean --version
python -B formal/check.py --all-local --replay --jobs 3 --threshold 1200 --measured 1200 --heads 500 --mathlib ../mathlib419 --random 1800 --lsm 1200 --dyadic 1600 --output checked.json
python -B verify.py --history --fresh checked.json
~~~

内存紧张可以减少 jobs。复核器分别比对源文件、记录的公理、逐模块重放计数和八组差分输出。平台字段可以不同。Lean 核心信任范围、编译器专用声明与可执行程序的区别见[形式化说明](formal/README.md)。快速验证 Std 部分不能代替带 mathlib 的实数定理。离线最优、反例搜索与大规模模拟另见[模拟器](sim/README.md)。第三方求解器只用于可选交叉检查。

## 3　存储内核和三方回放

~~~powershell
Push-Location engine
go mod verify
go vet ./...
go test -count=1 -timeout 2m ./...
Pop-Location
Push-Location bench
$env:GOWORK = 'auto'
$env:CGO_ENABLED = '0'
go mod verify
go vet ./...
go test -count=1 -timeout 2m ./...
Pop-Location
~~~

[内核测试](engine/README.md)还含进程异常退出、帧截断和竞态检查。Windows 上 `go test -race` 需要可用的 cgo 与 MinGW-w64 工具链。无原生库时可直接按[三方回放示例](bench/README.md)对照独立映射、Pebble 和原型。

## 4　Windows amd64 原生驱动

使用 Windows 11 amd64、Go 1.26.4、Python 3.13.5、LLVM-MinGW UCRT x86_64 的 clang、clang++、llvm-ar。原始环境使用 llvm-mingw-20261215。把编译器 bin 加入当前 PowerShell 会话的 PATH。在干净工作副本内运行以下命令。建议单独的 Python 虚拟环境。[下载脚本](evaluation/native_deps.py)校验固定 SHA-256，提取 conda-forge 的 RocksDB 9.8.4 和依赖，以及 PyPI lmdb 3.0.0 源包内 lib 目录的 LMDB 0.9.36。不会在仓库中分发外部引擎二进制。

~~~powershell
python -m pip install requests zstandard psutil==7.2.2
python -B evaluation/native_deps.py tmp/native-kit
New-Item -ItemType Directory -Force tmp/bench-data | Out-Null
$env:CGO_ENABLED = '1'
$env:CC = 'clang'
$env:CXX = 'clang++'
$env:GOWORK = 'off'
$env:PATH = (Resolve-Path tmp/native-kit/bin).Path + ';' + $env:PATH
Push-Location tmp/native-kit
clang -O2 -DNDEBUG -c lmdb/mdb.c -o lib/mdb.o
clang -O2 -DNDEBUG -c lmdb/midl.c -o lib/midl.o
llvm-ar rcs lib/liblmdb.a lib/mdb.o lib/midl.o
Pop-Location
Push-Location bench
go test -tags nativebench -run TestNativeDrivers -count=1 -v .
go vet -tags nativebench ./...
go build -tags nativebench -trimpath -o ../tmp/bench-data/native.exe .
Pop-Location
$env:MSKV_BENCH_BINARY = 'native.exe'
~~~

对照[测试日志](evaluation/native-tests.log)。设备名是 psutil 的磁盘计数器名。下面示例中 PhysicalDrive0 对应原机器的工作盘。先运行 `python -c "import psutil; print(list(psutil.disk_io_counters(perdisk=True)))"`，并用磁盘管理工具核对数据库所在卷。若无对应计数器可省去 device 参数，不能报告设备字节数。

### 小规模端到端测试

~~~powershell
$engines = @('mskv.collect','mskv.isolate','mskv.churn','pebble','rocks-native','lmdb-native')
$tag = 'repeat_' + [guid]::NewGuid().ToString('N')
python -B evaluation/run_suite.py --plan check --name $tag --ws-mib 96 --map-mib 512 --sample-every 4096 --engines $engines
python -B evaluation/disk_audit.py $tag
python -B evaluation/aggregate.py $tag --out "tmp/$tag"
~~~

### 全部 222 次原生回放

除汇总脚本外，运行器要求新目录。运行时间随同步写入速度而变，保留所有数据库会消耗数十 GiB 空间。下面每组都创建新目录，不覆盖原档案。

~~~powershell
$device = 'PhysicalDrive0'
$plans = @('study','heads','index','outofcore','sustained')
$groups = @()
foreach ($plan in $plans) {
    $repeat = if ($plan -eq 'sustained') { 1 } else { 3 }
    $name = $tag + '_' + $plan
    python -B -u -X utf8 evaluation/run_suite.py --plan $plan --name $name --device $device --ws-mib 96 --map-mib 512 --sample-every 4096 --engines $engines --repeat $repeat
    if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
    python -B evaluation/disk_audit.py $name
    if ($LASTEXITCODE -ne 0) { throw 'Disk audit failed' }
    $groups += $name
}
python -B evaluation/aggregate.py $groups --out "tmp/${tag}_tables"
~~~

## 5　历史组和补做归并

[verify_outputs.py](evaluation/verify_outputs.py) 的 COMMITS 列出对应的源码提交。依次为初版 uniform、调度和过滤 tuned、行地址 direct、热更新 churn、补做归并 drain 及原生 native。以保留所有提交的 Git 克隆读取。旧运行结果不能用当前源码的摘要替代。原始记录见 [evaluation/logs](evaluation/logs)，每组 manifest 提供数据规模、种子、重复次数、引擎顺序和源文件标识。早期 RocksDB 和 LMDB 使用 [Python 适配器](evaluation/replay.py)，与原生组分开统计。

补做实验需要已经执行的全套数据库。先构建普通 Go 回放二进制并运行原始六种策略，从这些库复制后再做检查。以下命令在新的 PowerShell 环境运行，使用同一 psutil 和本机工作盘。

~~~powershell
$env:CGO_ENABLED = '0'
$env:MSKV_BENCH_BINARY = 'settle.exe'
New-Item -ItemType Directory -Force tmp/bench-data | Out-Null
Push-Location bench
go build -trimpath -o ../tmp/bench-data/settle.exe .
Pop-Location
$src = 'hot_' + [guid]::NewGuid().ToString('N')
$dest = $src + '_drain'
python -B evaluation/run_suite.py --plan heads --name $src --repeat 3 --ws-mib 96 --sample-every 4096 --engines mskv.collect mskv.skip mskv.hold mskv.isolate mskv.churn mskv.churn-ab
python -B evaluation/settle.py --source $src --name $dest --profile rotating
~~~

如果某次试验在快照时仍有后台合并，settle.py 会拒绝比较。保留这些运行及失败原因，不能用归并中的快照和关库后副本拼出一个账单。核验已归档的 18 份副本统计只需第一节的离线命令。

## 6　如何解释复现

相同输入的 oracle 与结果摘要应一致。时间、空间、并行归并数、操作分位数和设备字节会变化。读取[观测与限制](evaluation/RESULTS.md)时区分逐调用吞吐、主循环墙钟吞吐、逻辑应用请求、文件分配、系统磁盘计数和引擎内部计数。仓库不包含用户数据库、构建缓存、机器凭据或外部论文全文。

## 硬容量、二项式排程与范围分组

~~~powershell
python -B -m sim.check_memoryless
python -B -m sim.check_overflow
python -B -m sim.check_pascal
python -B -m sim.check_short_lower
python -B -m sim.check_expansion
python -B -m sim.check_three_slots
python -B -m sim.check_reset
python -B -m sim.check_four_equal
python -B -m sim.check_four_slots
python -B -m sim.check_five_slots
python -B -m sim.check_six_slots
python -B -m sim.check_spare_slot
~~~

执行 `python -B verify.py --history --incremental --hard` 一并核对以上测试。前三组分别枚举逆重抽样的有理分支，核算按需推进的服务时钟和所有列区间，检查二项式总费、最小最大写入次数、切换与打包。第四组复核[分组下界](research/SHORT_LOWER.md)的宿主映射、短博弈、接手路径、补齐与有理参数证书。第五组复核[等正重下界](research/EQUAL_POSITIVE.md)的单位展开、临时件、两种零重叶段和重叠覆盖抽样。第六组精确积分[三件随机策略](research/THREE_SLOTS.md)的全部平移区间，逐切点核对点容量和每个子调用节省。第七组在四到八件上核对[多层增长费](research/RESET.md)。第八组核算[四件等正重](research/FOUR_EQUAL.md)证明的 321 个整数对。第九组核对[任意批重四件](research/FOUR_SLOTS.md)的有理数不等式、后缀分配和全部平移区间。第十组先核对[五件证明](research/FIVE_SLOTS.md)的三次多项式界，再按平移枚举核对每次节省。第十一组核对[六件证明](research/SIX_SLOTS.md)的子层费用曲线、增长损失和全部平移区间。第十二组实际生成[多一件的离线候选路径](research/SPARE_SLOT.md)并逐帧核验。支持 `--save` 的脚本省略该选项会对照已保存的结果。硬容量的审计会显式求解小规模离线问题，运行时间长于普通单元测试。理论范围见[论文问题清单](research/SECTION_51.md)。

`--hard` 还包括下方的七件 Python 检查。[七件证明](research/SEVEN_SLOTS.md)的主层另需 C++17 编译器。下例用 GCC，运行时保留断言。第一条命令检查分数参数、子调用的增长费用和有限历史，最后一条命令验证七件主层不等式。

~~~sh
python -B -m sim.check_seven_slots
g++ -std=c++17 -O3 -ftrapv sim/seven_certificate/seven_certificate.cpp -o seven_certificate
./seven_certificate
~~~

[多层分块](research/MULTILEVEL.md)、[按重量翻倍重启](research/DOUBLING_DISCOUNT.md)和[增长系数](research/GROWING_SPREAD.md)另有以下有限核对。渐近量词由手证给出。

~~~sh
python -B -m sim.check_nested
python -B -m sim.check_biased
~~~

单独执行 `python -B -m sim.check_hard_entropy` 可复查[随机对数上界](research/HARD_ENTROPY.md)。脚本对两套有理参数分别积分，核对各后缀的剩余重量、每步势函数下降及总增长费。[日志](sim/logs/hard_entropy.json)中的比值按百万分之一向上取整。此脚本独立于上面的历史测试集。

用 `python -B -m sim.check_hard_budget` 复查[主项为 1 的证明](research/HARD_BUDGET.md)。脚本枚举平移区间，分别累加期望费用和所有分支的最大增长费，并用独立的几何网格扫描核对传给子段的上限。[结果记录](sim/logs/hard_budget.json)含恰好到达门槛及一次跳过多个门槛的次数。

## 正批等重和最优比的等价输入

~~~powershell
python -B -m sim.check_equal_wait
python -B -m sim.check_reductions
python -B -m sim.check_action_game
python -B -m sim.check_batch_atoms
python -B -m sim.check_full_quote
python -B -m sim.check_five_frames
~~~

分别核对 [17/11 的六种停机分支](research/EQUAL_WAIT.md)、[输入化简](research/NORMAL_FORMS.md)和[批重比递推](research/SPREAD.md)。两个入口也包含在 `--hard` 中。保留断言，省略 `--save` 即对照存档。

[三帧策略](research/THREE_FRAMES.md)、[有界全量写价](research/FULL_PRICE.md)和[随机分段](research/RANDOM_RESTART.md)共用 `python -B -m sim.check_full_quote`。核对含重叠的离线动态规划、合成帧开支、超几何抽样和死亡取整。可选安装 `z3-solver` 后运行 `python -B -m sim.check_three_frame_z3`，查找 18 类实数代数反例。这两个脚本不执行通用的博弈消元。

[五帧策略](research/FIVE_FRAMES.md)用 `python -B -m sim.check_five_frames` 核对 988 条轨迹和 8,616 个前缀。可选安装 `z3-solver` 后运行 `python -B -m sim.check_five_frame_z3`，检查 45 组不等式。

[General 批内归约](research/GENERAL_PRODUCTS.md)使用 `python -B -m sim.check_general_products`，核对成员关系、离线与在线两向映射、冲突概率、输入与策略随机性的分离以及前缀代换。只需标准库。

[单旧批公式](research/ONE_COHORT.md)和[多批下的随机公式](research/RANDOM_TWO.md)共用 `python -B -m sim.check_arrival_phases`。它精确加权随机分支，核对 46,020 个单段前缀、1,032 项逐段不等式及 6,000 帧长序列。可选的 `python -B -m sim.check_overlap_z3` 用 `z3-solver` 检查关键代数式。

[等正批重三批精确值](research/THREE_EQUAL.md)使用 `python -B -m sim.check_three_equal`。标准库即可。核验 74 个分支、384 个见证、274 个区域和 1,096 个角点，并回放 2,449 条合法轨迹。

[第三批到来的原始区间](research/THREE_WAIT.md)另用 `python -B -m sim.check_three_wait`。它逐项计算六次插入的下界见证、三批上界的分区角点，并对照[运行记录](sim/logs/three_wait.json)。

## 增量搬运的两组前缀测试

在仓库根目录运行，Python 3.11 或更高版本，保留断言。以下命令只读已有日志，核对确定性统计和轨迹摘要。

~~~sh
python -B -m sim.check_incremental
python -B -m sim.check_buckets
~~~

也可执行 python -B verify.py --history --incremental 一并核对存档与历史。第一组核对逐次拷贝、工作窗口、未完工件数和一般覆盖最优。第二组核对不同级别之间的发布顺序、按键覆盖、墓碑、回收与分段切换。分别见[固定权搬运](research/INCREMENTAL.md)和[覆盖写](research/BUCKETS.md)。它们是 Python 测试，独立于 Lean 交叉测试帧数。两个脚本的 --save 选项会更新本地期望结果，只在主动重建样本时使用。

## 整页实验与当前键离线最优

下面的检查均为独立命令。测试会建立临时文件，正常运行不更新已存档的结果。使用 Go 1.22 以上。

~~~sh
python -B -m sim.check_owners
go -C paged vet ./...
go -C paged test -count=1 -timeout 5m ./...
go -C layout vet ./...
go -C layout test -count=1 -timeout 10m ./...
~~~

固定槽位的范围和核验见 [paged](paged/README.md)，自由布局对照见 [layout](layout/README.md)。两者分别提供竞态检测命令。八套 Lean 差分中，heads、cold、packed 分别核对旧参数、宽泛块费和标准块费。后者同时比较两套整页账单。
