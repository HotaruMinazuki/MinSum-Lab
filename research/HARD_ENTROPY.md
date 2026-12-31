# 随机硬容量的对数阶上界

**PROVED · 手证**　考虑固定非负加性权重，任一时刻至多 $k$ 件，只付新增文件的建造费。输入包括终点由对手预先固定，在线方逐批获知。允许空批、零重非空批、任意批重比和任意重叠的离线解。令 $R_k$ 为逐输入取期望、无加法项的最佳随机竞争比。用自然对数，有
$$
\boxed{\quad \ln k+\ln\ln k+o(1)=d_k\le R_k
\le (1+6/\pi^2+o(1))\ln k.\quad}
$$
下界见[递归输入分布](K_LOWER.md)。这确定了任意固定权下的阶 $\Theta(\ln k)$。本页上界主项系数约为 1.608。[后续算法](HARD_BUDGET.md)给子调用传递重量上限，已经把主项系数降到最优的 1。和[限制正批重比](EQUAL_POSITIVE.md)对照，允许零重非空批时，限制正批重比不改变随机最优比的阶。若同时去掉零重非空批，见[另一结论](BOUNDED_RATIO.md)。这里不涉及逐步收查询费的 Min-Sum 或随时间降价的模型。

[SciDis 固定稿 §4](https://github.com/OleSpjeldnas/scidis-discoveries/blob/8c189fd0b65ea12c058050cc675c7ad297bac36b/discoveries/randomized-k-component-dynamization-k-over-log-k/paper.md#4-method-construction-and-evidence)已用区间四边形不等式、非负点对分解和递归随机平移给出 $o(k)$。以下沿用这三项工具及本项目的[分开计价算法](K_UPPER.md)。改进在于跟踪每个新批进入下一层后还能看见多少旧重量，再利用离线写入次数控制批重熵。证明不依赖各层的无条件全并事件相互独立。

## 1　保留增长费的分解

具体算法及点容量证明见[分开计价 §§1–4、6](K_UPPER.md)。删去空批，保留零重非空批。每次递归调用先免费全并初始零重前缀，若有首个正批则将它们附到该批。本地以下从该正批开始编号，投影掉零重前缀不会提高离线费用。记 $w_i$ 为批重，$W_i=\sum_{t\le i}w_t$，$K_i=W_{i-1}$。区间最优减去区间总重记为 $E_j$，下标是容量。$E_j$ 不带区间时指本次整个调用。

所有 $j\ge2$ 层用同一个 $0<q\le1$。取 $C_1\ge1$，$c=C_{j-1}$，$\beta=\beta_j>0$，$C_j=c(1+\beta)$。每一层满足下列任一条件即可，$L=1/q$，最大值在零处用连续延拓。
$$
\begin{aligned}
 c&\ge\ln(1+1/\beta),\quad q\ge(1+\beta)/e,
 \qquad\text{或}\\
 c&\ge\ln(1+1/\beta)+\max_{0\le u\le1}(e^{Lu}-1)\ln(1/u).
\end{aligned} \tag{1}
$$

单件每步全并。多件首批全并，之后每步先按[点对更新式 (2)](K_UPPER.md)算进度 $b_i$，再加
$$
 \eta_i=\min(1-b_i,q w_i/K_i),\qquad z_i=b_i+\eta_i .
$$
若累计进度这一步穿过均匀平移后的整数则全并。其余步保留上一次全并的根，在每个无全并间隔内用一个独立的 $j-1$ 层调用。平移在本次调用内固定，进度只由本地输入决定，实际全并不清零进度。因而对 $2\le h\le i$，
$$
 \Pr([h,i]\text{ 内至少一次全并})=\min(1,\sum_{t=h}^i z_t).
 \tag{2}
$$

沿用[逐批增长费用](RESET.md)。令 $G_j(i)$ 为 $K_i\eta_i$ 加上该步所在子调用的 $G_{j-1}(i)$ 对本层平移的期望。子项用这个间隔的本地历史，若本层在 $i$ 全并则取零。单件、零前缀和首个正批的 $G$ 都是零。则
$$
 \mathbb E[\mathrm{ALG}_j]\le W_n+C_j E_j+\sum_i G_j(i).\tag{3}
$$
单件显然。给定本层平移后对子间隔应用归纳式，再取期望。每步首次写入总计 $W_n$。本层增长及所有子层增长正好构成上面的 $G$。子间隔的 $c E_{j-1}$ 用非负混合差分 $g_{j-1}(a,t)$ 分解。由 (2)，它与本层点对更新费的总和至多
$$
 \sum_{i\ge2} K_i b_i+
 c\sum_{2\le a<t\le n}g_{j-1}(a,t)
 \left(1-\sum_{r=a}^t z_r\right)_+
 \le C_j E_j.
$$
最后一步由[分开计价式 (5)–(9)](K_UPPER.md)的逐对收费和离线全并切点容量得到。子间隔开头的零重批可以留在 $E_{j-1}$ 的区间里，投影只会让归纳上界更小。此推导保留了子项与本层平移的依赖。

## 2　单个正批进入下一层时的剩余重量

固定一次调用，取 $w=w_i>0,K=K_i>0,m=K/w$。若本层在这一步全并，令 $M=0$。否则 $M$ 为最近一次全并与 $i$ 严格之间的批重之和，恰是子调用看到的旧重。恒有 $0\le M\le K$。对 $0\le u<m$，
$$
 \Pr(M/w\le u)\ \ge\
 \min\left(1,q\ln\frac{m+1}{m-u}\right),\qquad
 \Pr(M=0)\ge\min(1,q/m).\tag{4}
$$
取最大的 $h\le i-1$ 使 $W_{h-1}\le K-uw$。它存在，且 $W_h\ge K-uw$，包括 $h=i-1$ 的情形。从 $h$ 到 $i$ 只要发生过全并，就有 $M\le uw$。若 $h=1$ 此事必然发生。否则由 $z_t\ge\min(1,qw_t/W_{t-1})$ 和 (2)，其概率至少为
$$
 \min\left(1,q\sum_{t=h}^i \frac{w_t}{W_{t-1}}\right)
 \ge\min\left(1,q\ln\frac{W_i}{W_{h-1}}\right).
$$
代入 $W_i=K+w$ 即得。第二式仅用本步全并概率。这里必须包含当前批，否则第一式的分子少了 1。

定义
$$
 I(q)=\int_0^1\min\{1/q,-\ln(1-v)\}\frac{dv}{v}
     =\sum_{r\ge1}\frac{1-e^{-r/q}}{r^2},\quad
 \lambda=1/I(q),\quad
 \phi(x)=\lambda\big(\ln(1+x)+\mathbf1_{\{x>0\}}\big).
$$
等式可先对高度 $0<y<1/q$ 积分，各水平截面为 $1-e^{-y}<v<1$。展开 $-\ln(1-e^{-y})$ 的非负级数再积分即可。故 $I(q)\le\pi^2/6$，且 $q\downarrow0$ 时趋于此值。

**单步不等式。** 对上面的 $m,M$ 有
$$
 \mathbb E[\phi(m)-\phi(M/w)]\ \ge\ m\eta_i.\tag{5}
$$
当 $m\le q$ 时必全并，$m\eta_i\le m$。由 $m\le1$ 和对数凹性，
$1+\ln(1+m)\ge(1+\ln 2)m\ge I(q)m$。当 $m>q$ 时 $m\eta_i\le q$。用 (4) 并代入 $v=(1+u)/(1+m)$，
$$
\begin{aligned}
 \mathbb E\ln\frac{1+m}{1+M/w}
 &=\int_0^m\Pr(M/w\le u)\frac{du}{1+u}\\
 &\ge q\int_{1/(1+m)}^1\min\{1/q,-\ln(1-v)\}\frac{dv}{v}.
\end{aligned}
$$
比 $qI(q)$ 缺的部分至多
$$
 q\int_0^{1/(1+m)}\frac{dv}{1-v}
 =q\ln(1+1/m)\le q/m .
$$
这里用 $-\ln(1-v)\le v/(1-v)$。指示函数跳跃的期望至少为 $q/m$，补足这部分。乘以 $\lambda$ 得 (5)。

对调用层数归纳，子层的逐批界为 $w\phi(M/w)$，全并时同样为零。加上本层的 $K\eta_i$ 再用 (5)，得到
$$
 G_j(i)\le w_i\phi(K_i/w_i) \quad (w_i>0).
$$
这包含 $K_i=0$，单件也满足。零重批所有层的增长都是零。令 $W=W_n>0$，只对正批定义 $p_i=w_i/W$，$H(p)=\sum_i p_i\ln(1/p_i)$。由 $K_i+w_i\le W$，
$$
 \sum_i G_k(i)\le\lambda W(1+H(p)). \tag{6}
$$
全零输入费用为零，无须归一化。

## 3　离线写入次数给出的熵预算

在一个离线最优解中，每个正批挑一条写入次数最少的正重记录，次数记作 $r_i$。该批至少付 $w_i r_i$，于是 $\sum_i w_i r_i\le\mathrm{OPT}$。[二项式计数 §1](PASCAL.md)适用于任意重叠的离线路径，故 $N_r=\#\{i:r_i\le r\}\le\binom{k+r}{k}-1$。任取 $a>1$，用二项式级数得
$$
 Z=\sum_i a^{-r_i}=(1-1/a)\sum_{r\ge1}N_r a^{-r}
 \le(1-1/a)^{-k}-1=:Z_* .
$$
以 $a^{-r_i}/Z$ 为比较概率，非负相对熵给出 $WH(p)\le(\ln a)\mathrm{OPT}+W\ln Z_*$。代回 (3)、(6)，得到有限容量上界
$$
 R_k\le C_k+\lambda\ln a+
 \max\{0,1+\lambda-C_k+\lambda\ln Z_*\} .\tag{7}
$$
特别地取 $a=2k$，由 $(1-1/(2k))^k\ge1/2$ 知 $Z_*\le1$。若 $C_k\ge1+\lambda$ 则上界为 $C_k+\lambda\ln(2k)$。

## 4　参数和可执行版本

令 $n$ 为整数 $k$ 的二进制位数，取
$$
 L=1+\lfloor\log_4 n\rfloor,\quad q=1/L,\qquad
 \beta_j=1/(kn),\qquad
 C_1=B+L(11/4)^{L-1},
$$
其中 $B\ge\ln(1+kn)$ 且 $B=\ln k+O(\ln n)$。可以取 $b$ 为 $n$ 的二进制位数、$s$ 为 $1+kn$ 的二进制位数，令
$$
 B=s\left(\sum_{r=1}^b \frac{2^{-r}}r +\frac{2^{-b}}{b+1}\right).
$$
括号内用几何尾界从上逼近 $\ln2$，误差乘以 $s$ 为 $O(1)$。由 $e^{Lu}-1\le Lu e^L$ 及 $u\ln(1/u)\le1/e$，式 (1) 的最大值至多 $Le^{L-1}$。故第二套条件成立。又 $11/4<4$，从而 $L(11/4)^{L-1}=o(n)$。于是
$$
 C_k=C_1(1+1/(kn))^{k-1}=(1+o(1))\ln k,\qquad
 \lambda\longrightarrow6/\pi^2 .
$$
用式 (7) 的 $a=2k$ 即得开头的上界。所有层参数均为有理数，在有理输入上用随机位按需决定平移即可。这里没有给出低内存或低延迟保证。

另有适合小规模测试的参数。取 $q=1/2,C_1=2$。令 $T$ 为指数函数的 24 次泰勒部分和，将 $c/(T(c)-1)$ 向上取到 $10^{-9}$ 的整数倍作为 $C_j-c$，再取 $\beta_j=(C_j-c)/c$。因 $c\ge2$ 和 $T(c)\ge1+c+c^2/2$，有 $\beta_j\le1/4+10^{-9}$，满足 (1) 第一套条件。$I(1/2)>3/2$，可用 $\pi>3.14$ 和 $x=e^{-2}<0.136$ 代入 $\pi^2/6-x-x^2/(4(1-x))$ 验证。因此该版本的上界为 $C_k+(2/3)\ln(2k)$，固定精度递推只用于有限容量。

两套参数各跑 1,395 组输入，平移区间分别为 6,271 和 8,141 个。合计检查 28,894 个后缀和 11,341 个正重步骤。平移概率、递归费用和势函数中的对数区间都用有理数，系数用 $\lambda$ 的保守上界。另对每套参数的 117 个小输入交叉求解任意覆盖。两套参数共用测试输入的构造规则，未把测试数当作不同序列数。有限检查只验证实现与样例。

[层参数与控制器](../sim/hard_entropy.py) · [逐层平移积分及逐批核对](../sim/check_hard_entropy.py) · [复现实验记录](../sim/logs/hard_entropy.json)

~~~powershell
python -B -m sim.check_hard_entropy
~~~
