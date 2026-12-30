# 堆、截止时间栈和逐步快照

此处实现对应 [原始按步覆盖及有理价格](LEAN.md) 与 [自适应报价表](PRECISION.md)。调度控制器使用截止时间栈，每个池用左偏堆管理外件。可选输出接口直接遍历堆。下文的结构计数与原始模型的读写竞争比是两项不同的结论。

## 接口

- `Ticket.Machine.Leftist.next c i fresh fees` 对有理价格更新一次，初态为 `Leftist.start`。`Leftist.online xs p` 返回每个输入步末的有序文件列表。`Leftist.five` 适用于版本号互异、价格在版本出现后非增的输入。比较对象允许任意重叠覆盖。
- `Ticket.Dyadic.Heaped` 和 `Ticket.Dyadic.Quick` 均提供 `begin`、`width`、`materialize`、`decideStep`、`display`、`step`、`raw` 与 `projected`，参数约定同 [报价表](PRECISION.md)。两者的控制路径完全相同。`Heaped` 按优先级显示外件，与列表算法的输出顺序一致。`Quick` 直接遍历堆，显示顺序可能改变。
- `HeapRunner.lean` 使用 `Heaped`，批量及交互协议同 `PrecisionRunner.lean`。`HeapViewDemo.lean` 展示 `Quick`，`HeapTraceDemo.lean` 展示控制器的合并、比较及重标计数。

以下例子可用于检查任意步长、非连续版本号和空批次。`HeapTraceGrid` 导入两种输出和计数器。

```lean
import HeapTraceGrid
open Ticket Ticket.Machine Ticket.Machine.Raw.Fractional

def batches : List IDs := [[7],[],[20],[6],[],[],[12]]
def fees : Tape := fun _ x => ⟨x,3,by decide⟩
#eval Leftist.View.online batches fees
#eval (Leftist.Trace.ledger batches fees).length
#eval total Leftist.Trace.tests (Leftist.Trace.ledger batches fees)
#eval total Leftist.Trace.copies (Leftist.Trace.history batches fees)

def row (i x : Nat) := x * Dyadic.den batches i / 3
#eval Dyadic.Quick.raw batches row
#eval Dyadic.Quick.projected ⟨fun x => x % 2,fun x => [7,20,6,12].idxOf x⟩ batches row
```

## 控制与等价

| 模块 | 结论 |
|---|---|
| `StackOrder`、`StackCache`、`StackStep` | 正质量池的主截止严格递增。栈元缓存整个后缀中最早的主件或外件截止时刻。第一次出栈到第一个完全休眠的后缀，第二次按新截止接管。`Stack.pop_count` 证明弹出的池恰是触发池和接管池，最多压入一个新池。 |
| `StackJump`、`StackLive`、`StackPrecision` | 后缀最小值可直接决定跳跃窗口。跳过静默区间和无竞争的重复激活后，完整池状态仍然与参考调度相同。 |
| `Meld`、`Drain`、`HeapKeys` | 优先级先比较截止，再比较文件内最小版本号。该版本号与右链秩缓存于节点。`drain_ranked` 用非空文件及不同文件的记录互异证明排序的一致性。 |
| `HeapPool`、`HeapStack`、`HeapJump` | 整池到期时释放全部外件，提前触发时只释放到期外件，接管时合并旧堆并取刚好满足严格质量门槛的前缀。`update_eq`、`block_eq` 证明投回列表后的状态相同。 |
| `HeapScale`、`HeapLive`、`HeapPrecision` | 正整数倍重标不改变堆形、键次序和缓存秩。`Heaped.raw_eq`、`Heaped.projected_eq` 对任意整数报价和合法版本输入分别等于 `Dyadic.plan`、`Dyadic.physical`。真实价格五倍界的误差及单调条件另见 `real/Heaped.lean`。 |
| `HeapView`、`HeapViewLSM` | `View.Reorder` 允许每个输出帧独立排列文件，`Reorder.covers`、`Reorder.score` 保留覆盖及成本。`Reorder.project` 用虚拟文件唯一性证明重排前后命中同一旧槽，物理镜像均按到达顺序排列，因此清理空镜像和等价镜像后仍逐帧为排列。`Reorder.lsmScore` 保留按文件内最新版本计算的成本。 |
| `HeapViewPrecision`、`HeapViewCausal` | `Quick.raw_perm`、`Quick.projected_perm` 将直接遍历的输出接到参考路径。`Quick.causal` 独立比较两个前缀的状态，证明同一实现的显示顺序也满足前缀因果。`Quick.raw_five`、`Quick.projected_five` 使用裁剪后的有理报价。 |

`Quick` 的遍历用累积参数拼接输出，避免重复连接左子树。在一个含 F 个虚拟文件的帧中，`View.expose_visits` 的结构访问恰为 2F+1，计入空分支和栈尾。主件内部 ID 列表的连接、文件抄出、LSM 槽处理及掩码编码需另计。

例如依次插入五个版本，权重为 102、116、116、114、122，令每步每个版本的报价为该步分母乘以权重减一。末帧有序实现给出掩码 `16,3,8,4`，直接遍历给出 `16,3,4,8`。两个结果对应同一组文件。时间戳和键均取版本号时，LSM 模式也有这次重排。

## 结构计数

记 T 为步数，m 为非空批次数，V 为总版本数。`Ticket.Dyadic.Trace.controller` 对 `Trace.quick` 与 `Trace.heaped` 两条路径给出以下联合结论。自适应分母的指数上界为 B = ⌊log₂(10(V+1)(T+1)(T+2))⌋+1。审计函数保留日志供复核，在线决策本身不保存这些日志。

| 统计项 | 全输入上界 |
|---|---:|
| 控制器调用左右堆合并，计入空参数 | 24T+46m |
| 两侧都非空的合并调用 | 2m |
| 比较两个缓存键 | 4m⌊log₂(2m+1)⌋ |
| 实际重标次数 | B |
| 重标处理的池和外件节点 | 2mB |
| 重标时遍历栈、重建栈和访问堆，含链尾和空分支 | (4m+2)B |

**所有调用。** `HeapWork` 与 `HeapMeter` 根据唤醒、释放、接管和预并次数对照跳跃路径。令 Φ 为末态的文件数加池数，J 为代表轮数。旧计数器给出合并调用数加 3Φ 至多 3J+4m，且 J+7Φ 至多 8T+14m。`HeapTraceCount` 逐个递归函数证明调用日志长度恰等于旧计数器，故日志长度加 24Φ 至多 24T+46m。此项要求版本号互异。

**实际比较。** `HeapTrace` 至 `HeapTraceLive` 采用另一个势。每个池给 2，每个外件给 1，每个非空外件堆额外给 1。两个非空堆合并消耗一个堆的额度。删除堆根时，其节点及非空堆额度足以支付两个子堆的额外额度。接管睡眠池时，池的两单位恰能支付把主件作为单节点堆插入。触发池可把两单位留给新主件，多个触发池只需新建一个池。空批无触发时无需新主件。因而每个非空批新添 2，空批不增加额度。合并日志中每对操作数的大小和至多 2m，且各自满足左偏堆不变量。`Leftist.comparisons` 给出每次合并的比较数至多两侧各自 ⌊log₂(节点数+1)⌋ 之和。`Trace.live_test` 证明空参数不比较。上述非空合并和键比较的界无需价格单调，也无需版本号互异。

**重标。** `HeapTraceScale` 证明原始有理输入用 B = ⌊log₂ q⌋ 即可，其中 q 为实际读到的所有价格分母的最小公倍数。分母相同时直接保留旧栈。若分母改变，则新分母至少是旧分母的二倍。`HeapTracePrecision` 和 `HeapTraceGrid` 证明从报价缓存取出的有限价格精确产生审计的日志，并把 B 换成上述自适应指数上界。

**范围。** 这些计数只涵盖表列的操作。报价表目前每步读取全部已到版本，LSM 模式还依赖当前最新版本信息。获得这些信息、查找或比较记录、构造最小版本号缓存、生成显式输出、重写文件、复制 ID 列表和大整数位运算均有自身代价。有序显示时逐项弹出外件的代价独立于调度控制路径。`Quick` 避免了这部分弹出。表中的上界没有给出整套引擎的 CPU 延迟、内存占用或设备 I/O 保证。

## 复核

在 `credit` 目录运行。首个脚本从空临时目录串行编译，限制打印的证明依赖为 `propext`、`Classical.choice`、`Quot.sound`。两个差分脚本使用本机已有的依赖模块。`check_heap_view.py` 在独立临时目录复用 `HeapRunner` 的输入输出协议，将其绑定到 `Quick`。

```powershell
$lean = 'lean'
python -B check_heap_build.py --lean $lean
python -B check_heap.py --lean $lean --random 180
python -B check_heap_view.py --lean $lean --random 180
```

- `heap_build.json` 记录工具链、源码摘要、依赖检查及示例输出。
- `heap_check.json` 的种子为 20261231。430 个输入共 5109 帧，有序堆和列表输出的分母、掩码、顺序逐字节相同。4006 帧还由独立 Python 事件调度器和 LSM 投射核对。
- `heap_view_check.json` 加入上面五步输入的两种模式，共 432 个输入、5119 帧。分母及文件集合全部相同，两帧发生了预期重排。
