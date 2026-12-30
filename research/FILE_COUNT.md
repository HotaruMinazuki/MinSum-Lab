# 把首批写入和整页取整放在同一份账里

**PROVED · Lean 4.19。** 每次查询对每个可见文件付 1。写入按整件总载荷取整。在线还须按旧文件最初的完整大小，读取实际选中的合并源。离线可以重叠、部分重建、在空批时改组，只要求覆盖全局最新版本，可以不保留过时行，免合并输入读。当前墓碑仍须保留。非负实价在一个版本仍为当前版本期间可以下降。任意前缀，无附加项。

用 $B_*$ 和 $R$ 分别记比较路径的整块写入和探测，$C=B_*+R$。当块费为 $\lceil z\rceil$ 或 $\max(1,\lceil z\rceil)$，对**同一份**在线计划，写出块数 $W$、合并源读取块数 $I$、探测数 $R_A$ 满足

$$
W\le 3C,\qquad W+R_A\le 4C,\qquad I\le W,\qquad W+I+R_A\le 7C.
$$

| 模型 | 内部价格 | Lean 入口 |
|---|---|---|
| 标准取整，逐版本非增 | 原价 | [Packing.rounded_cost 与 seven](../real/BatchBound.lean) |
| 标准取整，LSM 当前头及文件任务 | 当前头原价，过时归零 | [Packing.billed、headed、rounded](../real/BatchDisk.lean) |
| 只知 $z\le b(z)\le z+1$ 的整数块费，连输入一起收 | $(\sqrt{17}-1)p/2$ | [Cold.physical](../real/FilePhysical.lean)，系数 $(11+\sqrt{17})/2$ |
| 同一宽泛块费，只计写出与探测 | 原价 | [Pieces.block_five](../real/FilePadding.lean)，系数 5 |

## 1　保留出生费

从[阈值调度](BALANCE.md)出发。虚拟加性问题中，已经被更新的版本价格归零，包括同一批内先后多次写入的早期版本。记 $x_i$ 为该批次刚到达时按这些规则计算的载荷，$B_0=\sum_i x_i$。令 $B_A,B$ 是在线和比较路径**未取整**的虚拟建造费。先在普通非增加性问题中证明，再转换为当前版本计价。

在首个非空查询节省的预算抵消观测误差后，保留出生费这一单独项。由 [Changing.deposit_grid](../formal/OnlyBatch.lean)、[Packing.paid](../real/BatchStream.lean) 和 [Packing.budget](../real/BatchBound.lean) 得

$$
 B_A+R_A \le B_0+3(B+R),\qquad B_A \le B_0+2(B+R).
$$

其中有限观测按原价给出。若提前用 $B$ 代掉 $B_0$，后面就损失了能抵消整块取整的一项。

## 2　新文件有两种来源

调度器在相邻输出帧间保留或合并完整的虚拟文件，新批也整体进入一个后继。在线文件在投射前是无重复的划分。令 $f_i$ 为当前虚拟文件数，$m_i$ 为非空批指示，$a_i$ 为新增文件数，$s_i$ 表示新文件中恰为本批全部记录的那一件是否存在。这里按记录集合判同，旧件沿用不计新增。

把 $f_{i-1}+m_i$ 个来源分给输出。每个输出至少要一个来源。除单独写新批外，每个新增输出至少需要两个来源，否则就只是沿用旧件。两件不能消耗同一个非空来源。于是

$$
 f_i+a_i-s_i\le f_{i-1}+m_i.
$$

见 [FileCount](../formal/FileCount.lean) 和 [OnlyBatch.lean_step](../formal/OnlyBatch.lean)。从空状态求和，非单批新增文件至多 $m=\sum_i m_i$，所有新增文件至多 $2m$。每个非空批所在的查询，比较方至少显示一件，因此 $m\le R$。这组限制只用在在线一方。

## 3　单独写一批时，比较方也要取整

令 $c_i$ 是比较方当步支付的全部新写块数。若有新记录，它在此前无法被覆盖。这些版本必须落在本步新增文件中。对 $j\in\{0,1\}$，令 $b(z)=\max(j,\lceil z\rceil)$，则

$$
 c_i\ge b(x_i)\quad(m_i=1),\qquad c_i\ge x_i\quad\text{总是成立}.
$$

第一式用了两件事。新增文件至少有一件，且各件块数之和为不小于新载荷的整数。即使同一批被拆开并混入其他旧件，也满足它。

若单独写了新批，其取整损失 $b(x_i)-x_i$ 至多 $c_i-x_i$。否则这项损失为零。其他新增件每件至多多花一块。因此，按第 2 节逐步相加，

$$
 W+B_0 \le B_A+B_*+m .
$$

[BatchPad.local_bill](../real/BatchPad.lean) 核对单步，[BatchStream.charge_from](../real/BatchStream.lean) 核对整条路径。在 $x_i=0$、$j=1$ 时，仍然使用了非空批要求新文件这一事实。全为空批时两边可取零。

代入第 1 节两式并用 $B\le B_*,\ m\le R$，分别得到 $W+R_A\le4C$ 和 $W\le3C$。每个已写文件只在退出且选作来源时至多读一次，按**出生块数**收费，故 $I\le W$。两式相加得到 7。

## 4　移到键值文件与当前版本对手

每个虚拟文件出生时，将含有的全局当前版本所涉及的键补齐到当时的同键前史，随后冻结。只写这些键的头。对于每个新建的非空像，都能找到一个本步新增的虚拟来源，其有效载荷完全相同。去空、去重、沿用和丢掉全旧文件均不增加写费或读取。因而可以在逐件取整后直接比较。比较方只保留当前版本时，用 [Resident.transfer](../real/PhysicalPrice.lean) 补齐到覆盖全部版本的比较路径，整块费用也不增加。见 [BatchLift.freeze_path](../real/BatchLift.lean)。

[Heads.run](../formal/TrimHeads.lean) 只询问当前键的报价并发出文件任务。[Packing.billed](../real/BatchDisk.lean) 用 [Pieces.charges](../formal/TrimPhysical.lean) 将上述界接到合并源、文件输出和探测数。这个定理对应的控制器仍允许保留虚拟历史。另有[固定槽位原型](PAGED.md)会删除过时任务，证明范围单列。

## 5　只知道取整误差时

如果只假定 $z\le b(z)\le z+1$，不假定单调性或次可加性，第 3 节的首批块费比较不总可用。例如 $b(1)=1,\ b(2)=3$，其余取上整，两个单位载荷拆开只需两块。此时保留 $W\le B_A+2m$。报价改为 $ap$，$0<a\le2$，[两份定价界](BALANCE.md)给出

$$
 a B_A+R_A\le4aB+3R,\qquad a B_A\le3aB+2R .
$$

两式分别乘 $a$ 和 $2-a$ 后相加，再除以 $a$。于是

$$
 2W+R_A\le (6+a)B+(5+4/a)R .
$$

取 $a=(\sqrt{17}-1)/2$，系数同为 $(11+\sqrt{17})/2\approx7.561553$。[FileIO.account](../real/FileIO.lean) 核验缩放，[FilePhysical](../real/FilePhysical.lean) 核验任务计费。若不收合并输入，取 $a=1$，直接由 $W+R_A\le4B+5R$ 得 5。旧的 6 和 9 仍是[不同缩放下的有效界](../real/MeterIO.lean)。

## 6　重放与适用范围

[sim/cold.py](../sim/cold.py) 中 `Cold()` 使用标准价格，`Cold(standard=False)` 选择宽泛块费模式。调用 `step(keys, price)`，传入本步按版本顺序排列的新键和可查询当前版本价格的函数。价格单位为块。空批传空序列。对精确有理数只用整数除法和整数平方根。

[check_heads.py](../formal/check_heads.py) 逐件核对 Lean 和独立 Python 的复用、合并源、行数、首批标识与原始块费。标准定价同时用有无最低一块两套账本，分别与[离线最优](OWNERS.md)比较。验证指令见[复现指南](../REPRODUCING.md)。

**OPEN。** 这里没有证明 4 或 7 为最小可能值。块计费不含排序、CPU、崩溃恢复、WAL、元数据和设备内部写放大。改成允许免费缓存命中及按未来访问序列布局的比较方后，见[外存下界](LAYOUT.md)。
