# 自适应报价与有限价格表

从 `formal/Clipped.lean` 依次导入 `PrecisionCache`、`PrecisionFast`、`PrecisionSupport`、`PrecisionTable`。实际调用的命名空间是 `Ticket.Dyadic.Cached`。`PrecisionDemo.lean` 展示一条含空批、重复键、同一步多个版本和报价末位波动的序列。`PrecisionRunner.lean` 是仅依赖 `PrecisionTable` 的标准输入接口。

## 每步调用

从 `Cached.begin` 开始，输入 `mode` 为 `none` 或 `some schema`，分别表示原始覆盖与带 LSM 投射的覆盖。`i` 从 0 起算，`fresh` 列出本次真正新增的版本号。

1. 调用 `width c i fresh`，得到报价分母 D。若已有 M 个版本（含本批），D 是严格大于 10(M+1)(i+1)(i+2) 的最小二次幂。
2. 为每个已到版本 x 取得本期整数报价 n。`formal/Clipped.lean` 的实价接口要求 D 与真实价格的乘积落在 [n−1,n+1] 中。调用 `materialize c i fresh row`，其中 `row x` 是该报价，尚未加 1。它顺序遍历所有到达版本，将本次上界与上次上界换算到同一单位后取较小值。新版本直接用 n+1。每个已到版本存一个自然数。
3. 调用 `decideStep mode c i fresh cache` 并保存它返回的下一状态。此阶段完全没有报价函数参数。调用 `display mode next` 得到当前覆盖。`step mode c i fresh row` 将第二、三步合在一起。

`Cursor` 只保留当前调度池、已见版本号、当前价格表与分母，以及 LSM 模式的当前文件投射槽。换表瞬间可能同时持有新旧两张表。表并未消除读取当前所有价格的工作。LSM 键目录、版本元数据、排序、投射和实际存储成本仍须由实现承担。此接口使调度和报价分离，并不宣称实现了每步常数 CPU 开销。

## 已验证的结论

- `width_eq` 与 `ready_table` 确定请求分母、表键域与分子，对当前版本数给出表大小上界。
- `update_local` 证明，只要所有存量文件内的版本号都在已见版本表中，报价函数在“已见加本批”之外可任意改变，完整池状态保持相同。
- `raw_eq xs obs` 给出 `Cached.raw xs obs = Dyadic.plan xs obs`。`projected_eq k xs obs` 给出 `Cached.projected k xs obs = Dyadic.physical k xs obs`。两条等价均对任意整数观测成立。真实成本竞争比仍需价格与观测之间的误差条件，以及对应模型的有效性假设。
- `raw_causal` 与 `projected_causal` 在输入前缀内只比较已到版本的报价及相关键与时间戳。

## 命令行

已有依赖的 `.olean` 文件时，从本目录启动。标准输入可由管道一次送入，也可采用双向交互。

```powershell
$env:LEAN_PATH = (Resolve-Path ..\formal).Path + ';' + (Get-Location).Path
lean -j1 --run PrecisionRunner.lean
```

批量模式每行一条独立用例。行首 `R` 或 `L` 标记模式，余下用分号分隔各步。每步按版本号 0、1、2……给出**所有当前版本**的 `键号:原始报价`，中间用空格分隔。尚无版本时用 `.`。旧版本键号不得改变。LSM 时间戳就是版本号。每例返回一行，按步分号分隔。每步为 `D|掩码,掩码`，每个文件的掩码是所含版本的二次幂之和。空帧只有 D 及竖线。

```text
L .;8:100;8:200 8:13;8:5 8:26
32|;128|1;512|3;1024|3
```

交互模式先单独发送 `@R` 或 `@L` 重置状态。逐步发送 `+ 8 9` 指明本批增加两个键，或者 `+ .` 表示无新增版本。调度器即时回复 `?D|当前版本数`。随后发送 `= 100 11` 给出所有已到版本的当期报价，尚无版本时发送 `= .`。返回的当前帧格式与批量模式相同。
