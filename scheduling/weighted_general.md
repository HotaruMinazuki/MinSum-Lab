# 加权出生检查把 General 上界降至 16 以下

**PROVED（手工推导，附有理数实现核验）**　本文与 [General 的统一构造](general_strong.md) 一起构成证明。对每个有限前缀，在相同的非负、有限、次可加且时间非增的集合建造费下，任取一般覆盖比较方案，写费为 $B$，读费为 $R$，有一个确定性在线算法满足
$$
\boxed{\mathrm{ALG}\le
\frac{2992549}{187200}B+\frac{799}{50}R
\le \frac{2992549}{187200}(B+R)} .
$$
最大系数约为 $15.985839$。模型允许重叠及空批期间重组。算法仍需访问当前集合价格表并求最小超集，不保证多项式规模的隐式求价算法。

## 1　规则

采用 [统一构造第 1 至 4 节](general_strong.md) 的最小超集映射、池、独立包、不可变文件、预并、剩余寿命触发和比较路径，及同文第 6 节的零档处理。令
$$
\lambda=13/8,\qquad \kappa=19/9,\qquad h=2/5,\qquad \alpha=5/26 .
$$
唯一改动是检查式。在当步所有调度轮之前，每个完整非空批后缀 $S$ 必须满足
$$
\lambda c_t(I_t)+\sum_F c_t(Y_F(S))\le\kappa c_t(S). \tag{W1}
$$
仍取起点最早的违反后缀，把全部入选正常原子和未激活的新批共同装包，送到最晚来源池。若没有违反，才把新批留给首轮调度。空批步也要检查现有后缀，其出生项等于零。

因为 $1\le\lambda<\kappa$，新批本身不可能违反 (W1)。违反时有旧来源池。取消后，起点更早的后缀已经通过，其他后缀的正常原子候选全部消失，所以 (W1) 在检查快照上成立。独立包的重写仍依靠同池后缀嵌套，费用由本次装包的后缀价覆盖。没有改变时钟、责任的迁移方向或物理文件的数量。

## 2　两条付款不等式

沿用如下记号。$W$ 是原子初价总和，$K$ 是其中被取消者的初价总和，$P$ 是各次装包的标称和，$B_0$ 是出生总价，$C$ 是其中未激活就装包的部分。$G$ 是无需利用任何正常原子服务位置即可由后缀比较路径支付的零档读取时间。已知 $0\le C\le B_0\le B$，且 $0\le G\le R$。

**按取消计费。** 对每次违反式求和，用旧正常原子初价和覆盖旧文件组价，得到 $\kappa P\le K+\lambda C$。每个正常交出的原子只能使用一次，不属于 $K$，所以仍有 $W\le B_0-C+P+(W-K)$。因此
$$
(\kappa-1)P\le B_0+(\lambda-1)C . \tag{W2}
$$

**按后缀比较路径计费。** 历史区间不交及同一快照文件、同一比较建造所对应的正常原子必同时交出，均与 [统一构造第 7 节](general_strong.md) 相同。对第 $t$ 步新建的比较后缀 $S$，可以分组支付的上限现在是 $\kappa c_t(S)-\lambda c_t(I_t)$。后缀比较路径在每个非空批恰作一次建造，故沿全部建造求和，减去的是 $\lambda B_0$。未遇新建造的正常原子仍从比较读取费用中扣除空闲位置 $G$ 后付款。因此
$$
\begin{aligned}
W&\le B_0-C+P+\kappa B'-\lambda B_0+(R'-G)/\alpha,\\
W+C+(\lambda-1)B_0&\le P+2\kappa B+(R-G)/\alpha .
\end{aligned}\tag{W3}
$$
权重 $\lambda$ 同时放大了 (W2) 的装包出生项和 (W3) 中的全部出生扣减项，两个方向都必须保留。

## 3　物理费用与精确常数

取
$$
A=2+\alpha/h+h+\alpha=799/260,\qquad
D=2+h=12/5,\qquad
\beta=\frac{A+D}{\kappa-1}=\frac{12807}{2600}.
$$
由 $h\le1/2$，预并金额和两个已熟位置的累计读取时长仍共同受预并预算控制。[统一构造第 8 节](general_strong.md) 的物理总账原样适用。依次用 (W3)、(W2)，
$$
\begin{aligned}
\mathrm{ALG}
&\le AW+DP+G\\
&\le 2\kappa A B+(A+D)P-A(\lambda-1)B_0-AC
  +\frac A\alpha(R-G)+G\\
&\le 2\kappa A B+\big[\beta-A(\lambda-1)\big]B_0
  +\big[\beta(\lambda-1)-A\big]C
  +\frac A\alpha(R-G)+G .
\end{aligned}
$$
这里 $\beta-A(\lambda-1)>0$，$\beta(\lambda-1)-A=23/4160>0$。用 $C\le B_0\le B$，建造项系数为
$$
2\kappa A+\lambda(\beta-A)=\frac{2992549}{187200}.
$$
读取项系数 $A/\alpha=799/50$ 大于 1，所以 $\frac A\alpha(R-G)+G\le\frac A\alpha R$。这就给出开头的界。

参数选择可从上式看出。固定 $h,\alpha,\kappa$ 后，消去 $C$ 的分界点为 $\lambda=1+A/\beta$。使用邻近的小分母有理数 $13/8$ 后，$C$ 仍有一个小的正系数，已经明确计入上界。这里不主张对所有算法最优。

## 4　核验

可执行入口是 [general_strong.py](general_strong.py) 中的 `Weighted`。同文件的 `Strong` 保留权重 1 的版本。每次调用 `Weighted().advance` 对应一步，连续输入须使用同一实例。也可调用 `run_tables(rows, policy=Weighted)`。

[check_weighted_general.py](check_weighted_general.py) 对每一步检查预算、取消守恒和物理文件数量，对每条比较路径逐件核验 (W1) 的付款上限、(W2)、(W3) 及零档读取不重叠。固定种子 222 的 [日志](check_weighted_general.log) 含 147 个输入、1,206 步、531 条比较路径和 45 个两种离线求解器的交叉验证。包括 137 次取消、132 次新批直接装包、124 次剩余寿命触发和 62 次零价重设。

~~~powershell
python -B scheduling/check_weighted_general.py
~~~
