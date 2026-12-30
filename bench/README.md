# 共用负载的 Go 回放工具

本目录将本地内核、真实 [Pebble v1.1.5](https://pkg.go.dev/github.com/cockroachdb/pebble@v1.1.5) 和独立有序映射核对器放在同一可执行文件中。每次启动只运行一个引擎。输入与输出的逐字节约定见 [protocol.md](protocol.md)，其他语言可按同一协议对接。核对器仅给出内容真值，不参与性能排名。另可在 Windows amd64 通过 [native.go](native.go) 接入 RocksDB 与 LMDB 的 C API。构建方法见[复现指南](../REPRODUCING.md)，结果见[同一 Go 客户端的对照](../evaluation/RESULTS.md)。

## 1. 快速复现

在本目录启动 PowerShell。下列一次性命令在同级 tmp 下创建新目录，不清理旧数据。首次构建需要 Go 访问已固定版本的依赖，后续可重用本地缓存。原型代码通过 `go.work` 与 `go.mod` 引用相邻 `engine` 目录。

~~~powershell
$env:GOWORK = 'auto'
$env:CGO_ENABLED = '0'
go mod verify
go vet ./...
go test -count=1 -timeout 2m -cover -v .
$work = Join-Path (Get-Location) ('..\tmp\smoke-' + [guid]::NewGuid())
New-Item -ItemType Directory -Path $work
$exe = Join-Path $work 'mskvbench.exe'
$trace = Join-Path $work 'input.jsonl'
go build -o $exe .
& $exe generate -trace $trace -profile phases -keys 384 -batch 8 -ops 400 -value 192
foreach ($engine in @('oracle','pebble','mskv')) {
    $db = Join-Path $work ($engine + '-db')
    $report = Join-Path $work ($engine + '.json')
    & $exe run -engine $engine -trace $trace -db $db -out $report -mem 65536 -cache 262144 -block 4096 -max-runs 6 -fan-in 4
    if ($LASTEXITCODE -ne 0) { throw 'Replay failed' }
}
& $exe compare (Join-Path $work 'oracle.json') (Join-Path $work 'mskv.json') (Join-Path $work 'pebble.json')
~~~

输出文件和生成的 trace 必须选用新路径。引擎数据库必须是新目录或空目录。生成器不接受直接覆盖，核对命令要求第一份是 oracle，后面是同步持久且无压缩的报告。若需主评测使用的程序名，可运行 `go build -o ..\tmp\bench-data\mskvbench.exe .`。构建本轮使用 Go 1.26.4、Windows amd64。Go 核心模块和 Pebble 依赖的下载校验在本机通过。

## 2. 控制变量与预置负载

每个生成的负载先写入 `-keys` 个不同键，每批最多 `-batch` 项，再运行 `-ops` 条命令。预填充计入所有结果。键为 9 字节，首字节为 ID 模 16，后跟 ID 的 64 位大端表示。值为固定 `-value` 字节的伪随机内容。默认种子 20261230，默认 `-limit` 为 32。初始填充不删除，后续写项目有 1/8 概率为删除，点读有 1/10 概率访问初始区域以外的键。

| `-profile` | 预填充后的操作 |
|---|---|
| `mixed` | 每条命令的选择概率为写批 20%、点查 55%、范围 13%、前缀 12% |
| `read` | 点读 |
| `write` | 批量写、覆盖与删除 |
| `scan` | 范围和前缀 |
| `phases` | 按操作序号分为纯写、点读、混合、扫描四段 |
| `hot` | 混合操作，每次选键有 90% 概率落入当前约 1/32 的局部区域，区域分段移动 |
| `overwrite` | 批量写，约 1/128 的键反复覆盖和删除 |
| `refresh` | 每 8 条一批写，循环刷新全部键，其余为点查或扫描 |
| `rotating` | 每 8 条一批写，循环刷新约 1/24 的键，按八段平移该区间，其余为局部倾斜的点查或扫描 |
| `shifting` | 同样的热点移动，每 32 条一批写，其余为点查 |

用 `-mem`、`-cache`、`-block` 设名义缓冲、缓存和块目标，单位为字节。默认值分别为 4 MiB、8 MiB、32 KiB。Pebble 使用一级配置继承至各层，每层启动时检查是否禁用压缩及块目标是否一致。Pebble 将缓冲预算分为两个名义 memtable，上限阈值 2。原型采用一份内存表含逻辑节点记账。原型的 `-wal` 默认是内存表的两倍，设置正值可单独限制当前 WAL 文件。无论哪种实现，实际工作集还需计索引、编程语言运行时和后台任务。

`-policy adaptive` 为工程版 Adaptive-Binary，`-policy none` 关闭策略任务但仍保留 MaxRuns 压力保护。`-unit` 控制每个模型单位的字节数。可在本包其他 Go 文件的 `init` 中将策略工厂注册到 `policies`。`-max-runs`、`-fan-in`、`-temp`、`-merge-rate` 对原型生效。其意义和成本边界见 [内核说明](../engine/README.md)。没有把该启发式策略当作论文算法的严格实现。可在[策略注册表](policy_extra.go)检查共享同一调度器的映射、过滤器、行位置表、整件回收、旧行省略与冷热隔离开关。

## 3. 实测记录和边界

* [smoke-avl/compare.json](smoke-avl/compare.json) 是当前 AVL 内存索引版本的三方一致性结果。448 条命令、1,352 项写入、2,089 行读取和重开后的 333 个键均通过。该轮原型在关闭前观察到 5 次刷表和 2 次已完成归并，尚有后台工作。小样本只用于验证内容和仪表。
* [smoke/compare.json](smoke/compare.json) 保存早期内存表遍历实现的核对记录，使用 128 KiB 缓冲。两轮资源参数和实现都不同，不据此计算性能提升。
* [回放测试](report_test.go) 覆盖独立手工边界 trace、七种生成器模式、取整分位与拒绝错误输入。边界文件 [edge.jsonl](testdata/edge.jsonl) 涵盖未命中、空值、同批重键、0xff、无上界、空前缀和重复删除。读结果和最终状态的预期摘要另由 Python 标准库映射模型计算并固定在测试中。
* 在本机预检中，Go 默认时钟对大量短操作给出零。本工具在 Windows 上改用 [QueryPerformanceCounter](https://learn.microsoft.com/en-us/windows/win32/api/profileapi/nf-profileapi-queryperformancecounter) 和 [QueryPerformanceFrequency](https://learn.microsoft.com/en-us/windows/win32/api/profileapi/nf-profileapi-queryperformancefrequency)。报告 `clock` 字段给出计时源、频率与 2,048 次空计时对的中位及 99 分位，没有事后减去开销。当前机器观测频率为 10 MHz，短耗时仍可能量化。
* `elapsed_ns` 是逐个操作耗时之和，`wall_ns` 包括解析、结果摘要和计时本身。关闭及恢复时间单独报告。按类型的吞吐可由 `count × 10^9 / sum` 计算，写类型的单位为批；写项目吞吐须改用 `write_items`。若需端到端服务时间，应另计后台任务、关库及重开，原型的关闭会取消未发布归并。
* `engine_metrics` 是主循环结束、第一次关库前的快照。Pebble 中 `ReadAmpSnapshot` 为引擎估计，原型 `PointProbes` 是实际探测次数，两者定义不同。应用层 WAL、刷表和归并字节可分项报告，不把它们解释成 SSD 物理写入。进程 I/O 包括 trace 的读取。日志中若存在无效计量或过低样本数，应改为单独注明。CPU 与工作集为本进程观测，不能混同名义数据库缓存上限。
* 直方图为常数个桶，精确分位另保存所有耗时，空间随命令总数线性增长。核对器把完整逻辑数据保存在内存。对大于物理内存的数据集，需另用外部有序核对程序或离线分片；此处不能据小样本宣称已测超内存稳态。
