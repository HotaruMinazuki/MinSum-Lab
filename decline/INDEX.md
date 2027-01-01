# 独立审计与研究交接

## 已证明的结果

下列结论为模型内手工证明。文中另列局部 Lean 命题及可执行检查。没有从这些界推导真实设备的吞吐或延迟。

| 适用范围 | 结论与入口 |
| --- | --- |
| 降权加性，允许重叠覆盖 | [五倍证明和对偶复核](PROOF.md)，同期保留整件 $239/35$ 版本。主项目另有[整件五倍](../research/FIVE_WHOLE.md) |
| 固定加性，最轻优先 | [在线转换与两种定义](lightest/PROOF.md) 给出 6 倍保证，允许空步归并 |
| 一般次可加且时间非增的完整价表 | [从包内恢复原表](general/RESTORE.md) 竞争比小于 8.720086，价表可能指数大。旧版 [Prefix](general/PREFIX.md) 小于 10.62 |
| 论文 General 的 R1、R2、R3 | [RestoreIntervals 和 RestoreMeasured](general/RESTORE.md) 小于 8.720086，累计 $O(m\log(m+1))$ 次精确区间询价，空步零次 |
| R1、R2、R3，要求线性询价 | [Representative](general/REPRESENTATIVE.md) 竞争比至多 11.997，任意前缀询价不超过 $1777m$，允许空步询价 |
| 无已付价反馈 | [Blind](general/BLIND.md) 每个非空批恰问一次，空批零次，竞争比小于 2000 |
| 值查询下界 | [总次数](general/TWO.md) 至少 $m-O(1)$，无反馈时另有[大集合宽度下界](general/WIDTH.md)。去掉 R2 后存在[指数级询价下界](general/ORACLE_LOWER.md) |

$m$ 指非空批数。各替代方案及精确计价接口见 [General 使用说明](general/README.md)。单步询价次数、累计次数、CPU 时间、存储空间与真实建造费是不同的指标。

## 适用限制和保留问题

* [降权最轻优先反例](lightest/DECLINE.md) 限制逐步预算转换。只限制累计预算时的一般结论仍为 OPEN。
* [纯读期间也允许后缀归并的反例](suffix/RENT.md) 针对规定的租金判定类。未据此排除其他后缀算法。
* [只在参与文件内判定过时版本](cold/COLD.md) 给出条件上界。额外重写总额是否由离线最优常数倍支付仍为 OPEN。
* 把 Representative 的进位网格完全删掉，仅在交出时检查代表的设想仍为 OPEN。较早交出的身份可能在下一次结算前被取消，无法由共同快照的存量自动支付。已证明的版本保留几何网格和紧邻测试。

## 复现

从本目录执行 `python -B reproduce.py`，顺序运行各证明稿中的测试命令，Lean 使用单线程。只查内部链接和命令目标时执行 `python -B reproduce.py --links-only`。不需要访问网络。公开命令共 54 条，见[首批 52 条](reproduce.log)和[补充两条](supplemental.log)。脚本同时核对各文档相对链接。日志记录了这些命令在测试环境中的输出。
