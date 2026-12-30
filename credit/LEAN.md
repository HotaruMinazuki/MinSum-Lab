# 分数价格、流式状态与跳跃次数的 Lean 证明

本文配合 `formal/Theorem.lean` 中的五倍定理。核心接口在 `Ticket.Machine.Raw.Fractional`。采用有限列表、任意自然数版本号和每条观测独立的非负分数，允许零价、空批和版本出生后的降价。版本号在展平后的整条输入中互异。比较对象是一般重叠覆盖，按相邻帧的集合差计建造费。

## 使用

在项目的 `credit` 目录运行以下命令，可用 Lean 4.19.0 和 Python 3.11 以上版本复核。工具链在系统路径时省略 `--lean` 参数。

```powershell
python -B check_live.py --lean 'lean'
```

脚本在本目录的独立临时目录中复制源码，并从空模块目录串行重编。核验 `#print axioms` 结果时仅接受 `propext`、`Classical.choice`、`Quot.sound`。摘要、源码摘要值、已打印的公理依赖及示例输出写入 `live_check.json`。这项检查覆盖本说明的证明链。LSM 层另见项目的 `formal` 目录。

导入 `Work` 后可直接调用以下函数。程序本身不接收有效性证明。要套用竞争定理，需要证明 `Raw.valid xs` 与 `Decreasing xs p`。

```lean
import Work
open Ticket.Machine Ticket.Machine.Raw Ticket.Machine.Raw.Fractional

def xs : List IDs := [[], [9], [], [3], [11], [], []]
def p (i x : Nat) : Fee :=
  if x = 9 then
    if i < 2 then ⟨3,2,by decide⟩ else ⟨1,3,by decide⟩
  else if x = 3 then ⟨17,5,by decide⟩
  else ⟨0,1,by decide⟩

#eval accelerated xs p
#eval (timed xs p).rounds
#eval volume xs p
```

- 服务端可以保留 `Live` 状态，以 `empty` 开始。第 `i` 步从零编号，调用 `fastUpdate c i fresh fees`，由 `cover next.pools` 取当前物理文件。`fees` 只需提供已到版本的现价。`fastUpdate_eq` 对所有参数证明状态与逐 tick 更新一致。
- `accelerated xs p` 顺序处理列表，输出原始步骤的末帧。`accelerated_five` 给出五倍界。`accelerated_causal` 在前缀内只比较已经出现的版本的价格，等价分数可用不同分母。
- `timed xs p` 同时给出 `.output`、`.final` 和 `.rounds`。`timed_eq` 确保输出与 `accelerated` 完全一致。`volume xs p` 为单独的审计器，重走相同的控制路径计数，无须随生产路径执行。
- `FractionalDemo.lean`、`LiveDemo.lean`、`AcceleratedDemo.lean`、`TimedDemo.lean`、`WorkDemo.lean` 给出运行示例。上述输入使用的前缀公分母依次为 1、2、6、30、30、30、30，共 17 轮。另一个单例的分母为 10²⁴，一次孤立续约跳过 10²⁴−1 个 tick。

## 证明链

| 文件 | 证明内容 |
|---|---|
| `Trajectory.lean` | `Path.faithful` 将按步的一般覆盖转成极大连续存续区间。文件按所含版本集合比较，版本排列变化不收费。`grid_bridge` 把离散建造费加读费乘网格宽度写成恰等的列成本。 |
| `Issue.lean` | `Harvest.receipt_legal` 由实际释放列表逐单位构造标记。零成本非空批有单独的当期档案标记。 |
| `Snapshot.lean` | `Path.sample_total` 证明每步取末帧后的差集建造费及查询费受完整 tick 轨迹支配。`total_ticks` 展开两种成本。 |
| `RawInput.lean`、`Endpoint.lean` | 从原始批次定义出生步、已到集合及输入合法性。`endpoint_visible` 证明调度器无法依赖未来版本的价格。 |
| `Magnify.lean`、`ZeroBlock.lean`、`Scale.lean` | `Machine.online_scale` 同时放大网格和分子时保持文件及其顺序。正权文件空等，零档每个细 tick 续期，细块末恰对齐。 |
| `Rational.lean`、`Fractional.lean` | 用公共细网格比较任意两种单位。`Fee.exact_units` 严证整除时换算无损。`stream_eq` 说明每个前缀单独选择最小公倍数的参考输出与任意兼容全局网格相同。 |
| `Boundary.lean`、`Live.lean` | `banks_scale` 保证隐藏池状态也正确缩放。`context_ok`、`onlineFees_eq` 证明增量实现与前缀重放一致，不需预知总长度、公分母或未来价格。 |
| `Rotation.lean`、`Jump.lean`、`Accelerated.lean` | `Jump.segment_eq` 和 `fastUpdate_eq` 保证跳过空窗、零档续期、孤立单文件周期后完整终态不变。对任意银行列表成立，不需要排序不变量。 |
| `Potential.lean`、`Events.lean`、`Meter.lean` | 精确追踪无新批区间里的控制轮数，避免按分母大小计时。 |
| `Timed.lean`、`Work.lean` | 将控制轮数和结构操作分别累加到整条输入，并提供可执行计数。 |

## 跳跃计数的推导

令 Φ 为物理文件数加池数。主文件由基座与记账前缀组成，只计一个文件。分母放大时 Φ 不变。空闲时一次跳到首个截止或本步末端。若最早到期的单文件可以独自续约，记距离下一冲突或步末有 d 个 tick，本次建造的质量为 w。

- 单文件质量为正，跳过 ⌊(d−1)/w⌋ 个完整周期。减一是为了保留同时到期和触发接管的边界。若一个周期也放不下，走原调度器的一次触发。
- 单文件质量为零，可直接把档案截止时间推到下一次冲突或步末。区间里的价格固定，没有新批到达，任何中间续约都不改变文件。

`Jump.jumps_bound` 证明无新批的区间中，跳跃调用数加 7Φ末 不超过 7Φ初 加 7。证明用七个可以重叠的情形，写成 `Meter.lean` 的 `Bound`。下表中余量指跳跃数加 7Φ末 减 7Φ初 的上界。

| 余量 | 已知条件 |
|---|---|
| 1 | 当前触发必让 Φ 下降，包括只有外件到期，或首池和其他池同时触发。 |
| 2 | 空窗结束后必遇上述情形，或已经到末端。 |
| 3 | 首池为独自到期的单文件，下一次外部事件或步末距离不超过它的续期长度。 |
| 4 | 势能不变后形成的前置单文件池仍在，且当前有触发。 |
| 5 | 同样有前置单文件池，当前可能先经历一个空窗。 |
| 6 | 当前有触发。 |
| 7 | 一般情况。 |

这里的“前置”在 `Jump.Front` 中精确定义为首池无外件，且它已经到期或根截止严格早于其余所有池根。无新批的一次触发若 Φ 不下降，则 `unchanged` 保证下一个状态有这样的首池。若后续又到了独自续期的最后一个周期，便由 `near_clash` 保证下一次空窗结束时要么碰到势能下降，要么已经步末。整个证明按剩余 tick 数作强归纳，每次选择都证明了严格进展。

令 T 为步骤数，m 为非空批数。每步首 tick 另计一轮，它在空批时不会增加 Φ，否则至多增加 2。其余区间套用上式，跨步相消后 `timed_bound` 给出

```text
rounds + 7 Φ末 ≤ 8 T + 14 m ≤ 22 T
```

这不要求输入合法性或价格下降。竞争比另需输入条件。轮数界对任意分母成立。

## 结构操作的推导

在每步首 tick 和每次跳跃的起始 tick 记一次代表性操作。空窗起点没有动作。跨越重复续期时仅记第一次，后续周期用算术跳跃。`volume` 报出以下字段。

| 字段 | 记账口径 |
|---|---|
| `woken` | 触发的池数 |
| `removed` | 触发时释放的主文件及成熟外件数 |
| `adopted` | 本次接管的其他休眠池数 |
| `absorbed` | 打包进入新主文件记账前缀的文件数 |
| `extra` | 总操作量中扣除无新批触发时的第一对“醒池和释放主文件”，每次至多扣 2 |

记前四项之和为 A。`harvest_balance` 逐池证明，进入装配前保留的外件和休眠池势能，恰好等于 Φ初 减掉前两项。`assemble_balance` 证明新池贡献至多 2，每次接管和吸收都会各抵消一个单位。跳跃剩余部分没有新批，势能不会上升。由 `volume_bound` 可得

```text
A + Φ末 ≤ 2 rounds ≤ 44 T
adopted + absorbed ≤ extra ≤ 2 m − Φ末
```

这是结构项数和控制轮数的证明。列表实现仍会扫描价格、文件和池并可能排序，分母最小公倍数也可能占用较多位。此处没有给物理硬盘吞吐、索引维护费、实际 CPU 时间、最坏尾延迟或特定堆实现的等价性作承诺。
