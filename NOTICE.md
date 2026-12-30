# MinSum-Lab · Attribution and rights / 署名与权利

**胡海波 · Haibo Hu · [@HotaruMinazuki](https://github.com/HotaruMinazuki)** · [Citation metadata](CITATION.cff) · [Verified snapshot](https://github.com/HotaruMinazuki/MinSum-Lab/tree/v1.0.0)

Copyright © 2026 Haibo Hu (胡海波, GitHub @HotaruMinazuki). All rights reserved to the extent held in original, copyrightable contributions to this project, including its proof exposition, formalizations, source code and documentation. This notice grants no open-source license. Applicable law, the [GitHub Terms of Service](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service), statutory exceptions, and existing third-party rights and licenses remain in force. The notice makes no exclusive claim to mathematical facts, theorems, algorithms or methods as such. Prior work, external dependencies and their authors retain their own attribution.

本项目署名为 **胡海波（Haibo Hu，GitHub @HotaruMinazuki）**。对其依法享有权利的原创证明表述、形式化代码、程序和文档保留全部权利。本声明未授予开源许可。依法允许的使用、GitHub 平台条款允许的查看与派生仓库、第三方已有权利和许可均不受影响。不主张独占数学事实、定理、算法或方法本身。引用所依据的模型及前人成果时，请同时注明[相应来源](research/LITERATURE.md)。

The project used OpenAI Codex for research, proof development, implementation, testing and editing. This record identifies the project and version for attribution. It does not assert sole human authorship, legal registration, independent peer review or priority over prior research.

项目使用了 OpenAI Codex 辅助研究、推导、形式化、编程、测试和编辑。这里记录的是项目署名与版本，不代表全部工作由个人手写、版权登记、独立同行评审或首创权认证。

## Citing the first verified version / 引用首个核验版本

> Hu, Haibo (胡海波). (2026). *MinSum-Lab: Online Min-Sum Dynamization, Lean Proofs and KV Experiments* (v1.0.0). [GitHub](https://github.com/HotaruMinazuki/MinSum-Lab/tree/v1.0.0). Commit `0cfeb8c1e1954528ef9e0840669f9008b270359b`.

The GitHub handle **HotaruMinazuki** identifies **Haibo Hu (胡海波)** for this project. The first nine commits use the Git display name **MinSum-Lab**. The annotated tag records the public project attribution **HotaruMinazuki** without altering those commits. The tag points directly to the verified historical files. This notice, the citation file and the checksum list were added afterward. For results introduced later, cite the commit containing the result.

本项目使用的账号 **HotaruMinazuki** 对应 **胡海波**。最初九次提交的 Git 显示名为 **MinSum-Lab**。附注标签保留 **HotaruMinazuki** 的项目署名。原提交没有改写。以下校验值对应加注署名前的原始文件。本声明、引用文件及校验清单另行提交。引用后续新增结果时请注明相应的新提交。

| v1.0.0 | Identifier |
|---|---|
| Annotated tag object | `f8fb0c414ad98381413bdef412078b39a5cdcb93` |
| [Original commit](https://github.com/HotaruMinazuki/MinSum-Lab/commit/0cfeb8c1e1954528ef9e0840669f9008b270359b) | `0cfeb8c1e1954528ef9e0840669f9008b270359b` |
| Git tree | `67968604517aeba0f1be70c26f1b2e3127109085` |
| [2,823 file checksums](v1.0.0.sha256) · SHA-256 of list | `a225b2d009b6c230ef010e307c5ecdcb6b4cdc360e834db4091d6415f365d135` |
| [Proof exposition](https://github.com/HotaruMinazuki/MinSum-Lab/blob/v1.0.0/research/BALANCE.md) · SHA-256 | `84adf020c3eeb826cc0f91b17b6814615da46c6486282a8a08eed7585ac120bd` |
| [Lean report](https://github.com/HotaruMinazuki/MinSum-Lab/blob/v1.0.0/formal/full.json) · SHA-256 | `ac66f29b9928367d02e7e8facf9d0f27fccbb7655c2536494cf16e3e18f70932` |
| Lean source digest in the report | `690db09bc9c5b21742dbbaa4156d551d9cbab1781c0382b3c23be1709cf1b812` |

The snapshot includes 297 Lean modules, 11,271 replayed declarations including 6,993 theorems, and 199,312 differential frames. The fixed-weight bound is 3, the nonincreasing-weight and paper LSM bound is $2+\sqrt{3}$, and the cold-block bound in this version is 9. The version records the proved upper bounds. The least possible factors remain open.

## Checking the original files / 复核原版

From a full clone of the current repository, create a separate checkout. The checksum list uses the committed bytes, including original line endings. The commands below use Git and Python 3.11 or later.

~~~sh
git rev-parse 'refs/tags/v1.0.0^{}'
git -c core.autocrlf=false worktree add --detach ../MinSum-Lab-v1.0.0 0cfeb8c1e1954528ef9e0840669f9008b270359b
python -c "from pathlib import Path as P; from hashlib import sha256 as H; lines=P('v1.0.0.sha256').read_text(encoding='utf-8').splitlines(); assert len(lines)==2823 and all(H((P('../MinSum-Lab-v1.0.0')/s[66:]).read_bytes()).hexdigest()==s[:64] for s in lines); print('2823 files OK')"
cd ../MinSum-Lab-v1.0.0
python -B verify.py --history
~~~

For a new Lean kernel replay, use the [instructions in v1.0.0](https://github.com/HotaruMinazuki/MinSum-Lab/blob/v1.0.0/REPRODUCING.md). File checks compare versions. They do not by themselves check the proofs.
