# 325 个模块的归档如何核对两份检查脚本

[原报告](full.json)和[当时提交的脚本](check.py)自 [14eaf06](https://github.com/HotaruMinazuki/MinSum-Lab/commit/14eaf06ebfcd505ac7f49b0818b37920cbe55c30) 起存在一处可复现的差异，V2 快照也保留了这处差异。不改报告、历史版本或任何证明。新版[离线校验](../verify.py)分别核对两份脚本。V2 自带的旧校验入口会在此停止。

## 证据和范围

构建过程启动时按 Python 已加载的列表选模块。逐模块编译、内核重放和差分检查完成后，脚本才从磁盘读入自身与相关文件，记录到 `check_sha256`。当时准备另一组检查的两处修改进入了这个末尾读数。

1. 在实数模块列表的 OverflowBound 后加入 TwoHost、HostPath、ShortBound。
2. 在 Ticket.Pivot.lower 前加入 22 项 Ticket.Short 的公理报告要求。精确顺序见 [at_shutdown](../verify.py)。

这两处修改来自当时的脚本修改记录。将它们应用于提交的启动脚本，逐字节得到原报告保存的末尾指纹。只按 LF 统一行尾。

| 对象 | SHA-256 |
|---|---|
| 原始归档报告 | `264eac79db485e14bee116830533a865553bfee4e46667447befbc822dd24295` |
| 提交的启动脚本 | `c965036518df5c9518763f54822435aded8e31dc6e86a0145babfdd252b8626d` |
| 两处增补后的脚本 | `0087439da02d9f30bd2d1669460ad6179be7e762979ae06738191587e681dbe1` |

归档中没有这三个模块，也没有这些 Ticket.Short 报告。提交脚本的 `proof_sources(True, True)` 返回与归档完全一致的 325 个模块及顺序，两组必查的声明全在报告里。其余 26 项检查文件、325 个源模块和重放器逐一直接校验。

## 复现

在仓库根目录运行以下命令。第一条用原报告核对两种脚本状态，第二条只检查模块选择和必查名单。

~~~sh
python -B verify.py
python -B -c "import sys,json; sys.path.insert(0,'formal'); import check; d=json.load(open('formal/full.json', encoding='utf8')); assert check.proof_sources(True,True)[0]==d['modules']; assert (check.REQUIRED|check.REAL_REQUIRED)<=d['axioms'].keys()"
~~~

对独立生成的新报告仍要求检查脚本指纹与当前文件直接相符。使用 `--fresh` 时比较两次实际启动的文件、源模块、重放器、重放结果、公理和各差分输出。请保持整个构建期间的工作树不变。此离线核对只能验证已存数据的一致性。它既不能证明构建过程的实际时序，也不会重新运行 Lean，更不覆盖后来的手证。
