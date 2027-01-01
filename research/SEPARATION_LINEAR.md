# 正批两两分离的门槛可以降到渐近等于容量

**PROVED · 手证。** 沿用[分离权比算法](SEPARATED_SPREAD.md)的固定权、仅计建造、硬容量、可重叠比较路径和预先固定输入。每个正批比较总重。允许零重非空批，正批的到达顺序任意。对 $k\ge2$，令
$$
 \Lambda_k=1+\frac{e^{d_{k-1}}-1}{d_{k-1}} .
$$
若任意两个正批的大者至少是小者的 $\Lambda\ge\Lambda_k$ 倍，则最佳随机期望竞争比精确等于 $d_k$。由[递推渐近式](K_LOWER.md)，$\Lambda_k\sim k$。例如容量 7 时，$\Lambda_7=6.42182788\ldots$，$\Lambda=7$ 足够。这只是充分条件，不主张该门槛必要。下界沿用[分离下界](SEPARATED_SPREAD.md) §4。这里给出更强上界。

## 1　从切点保留到达分布

$j\le6$ 的递归调用使用[已知精确策略](SIX_SLOTS.md)。以下固定 $j\ge7$ 层，参数及控制器沿用[分离权比算法](SEPARATED_SPREAD.md) §1，包括式 (1) 中的子调用节省。写
$$
 c=d_{j-1}>8/3,\quad \rho=e^{-c},\quad q=c/(e^c-1),\quad
 \tau=1/(\Lambda-1)\le q=\frac{c\rho}{1-\rho}<1/4 .
$$
这里用了 $(e^x-1)/x$ 在 $x>0$ 递增。由 $d_6>8/3$（也见[六件的分数证书](SIX_SLOTS.md)）和 $e^{8/3}>100/7$，有 $\rho<7/100$、$c\rho<1/5$、$c^2\rho<1/2$。每个连续子段继承分离条件。任意一组正批中的最大批重 $u$ 以外，其他正重的**总和**都不超过 $\tau u$，这是几何级数求和。因此每次新最大值都是满足 $w_t\ge K_t/q$ 的强制全并，非最大值都达不到该门槛。

只需替换切点证明。按原文 §2 固定切点 $s\ge2$，假定超额并在首次跨量达到 1 时截断，$K_s=1$，末帧为 $T$。$T=s$ 时已矛盾，以下设 $T>s$。记 $b$ 为 $s$ 前最后一个大跳（首正批亦计），则 $[s,T)$ 没有大跳，$a\le b$ 的左端不贡献正的跨越分配。设
$$
 V=\sum_{b<h\le s} w_h,\qquad W=\sum_{s<h<T} w_h,\qquad
 E=E_{j-1}(s+1,T).
$$
有 $V+W\le\tau$，因为这部分不含截至 $T-1$ 的最大值，而该最大值至多为 $K_s=1$。若这部分没有正批，无增长，结论立即成立。否则设其中最大正批的重量为 $u$，位置为 $p$。由分离还有 $u\le\tau$ 和
$$
 V+W-u\le\tau u\le\tau^2\le\rho/(1+W).                     \tag{A}
$$
末步用 $c^2\rho(1+W)/(1-\rho)^2<1$。

在 $[s+1,T]$ 的最优后缀路径上令 $R_i$ 为批 $i$ 的重写次数。对 $s<i<T$ 令 $P_i$ 为右端严格晚于 $i$ 的跨越分配量，含截短的末笔。原文拼接证明可以把左端区间改成任意 $[a,s]$，$b<a\le s$。故这部分左端在 $P_i$ 中贡献至多
$$
 (R_i+1)\sum_{a\le h\le s}w_h.                            \tag{B}
$$
特别地 $P_i\le\min(1,(R_i+1)V)$。

设 $B=K_{s+1}=1+w_s$，$K_T=B+W$。沿用原文 $r_i,\Delta_i$，$r_i$ 为增长前的对数，$\Delta_i$ 为增长引起的势变。按时间递推
$$
 X_i=\sum_{s<h<i}w_h(r_h-c\rho)_+,\qquad X=X_T.
$$
首步 $\Delta_s\le0$，故 $K_i r_i\le cP_i+X_i$，从而
$$
 \frac{X_{i+1}}{K_{i+1}}\le \frac{X_i}{K_i}+
 \frac{c w_i}{K_iK_{i+1}}(P_i-\rho K_i)_+ .
$$
记 $A_i=K_T/(K_iK_{i+1})\le 1+W$，则 $\sum_{s<i<T}w_iA_i=W/B$。用 $E=\sum_{s<i<T}w_iR_i$ 得
$$
 X-c\rho E \ \le\
 c\sum_{s<i<T} w_i A_i
 \left[P_i-\rho K_i-\frac{\rho R_i}{A_i}\right]_+.          \tag{C}
$$
这里用了 $(x)_+-h\le(x-h)_+$ 对 $h\ge0$ 成立。严格右侧的点对已支付 $c\rho E$，剩下只需支付 (C)。保留 $K_i$ 让每步系数能通过 $1/K_i-1/K_{i+1}$ 求和，省去统一放大因子。

若只要求两次大跳间新增总重至多上次大跳后总重的 $\rho$ 倍，则 $V+W\le\rho$，从而 $V\le\rho/(1+W)$，由 (B) 知 (C) 右侧为零。这种充分条件甚至无需 $c>8/3$。以下用到正批之间的额外分离。

## 2　最大正批的三种位置

**$p>s$。** 由 (A)，$V\le\rho/(1+W)$，同理 (C) 右侧为零。

**$p<s$。** 令 $P^*$ 为全部跨越分配中左端不晚于 $p$ 的部分，含截短的末笔。记 $v=V-u$。由 (B) 取 $a=p+1$，得到 $P_i\le P^*+(R_i+1)v$。由 (A)，有 $v\le\rho/(1+W)$，所以 (C) 中每个正部都至多为
$$
 [P^*-\rho+v]_+\le P^*(1-\rho+v).
$$
由于 $W\le\tau u-v$，(C) 右侧至多为
$$
 cWP^*(1-\rho+v)
 \le cP^*\tau u(1-\rho)\le c^2\rho u P^*.
$$
第一步用 $\tau u\le1-\rho$。对任何计入 $P^*$ 的正分配 $\alpha$，其进度区间必经过 $p$。该步未饱和，否则本分配为零，故前置进度至少为 $q u/K_p\ge q u$。按[四件证明式 (3)](FOUR_SLOTS.md)的计算，跨越势降除 $c\alpha$ 外，至少多
$$
 \frac{c\alpha q u}{1+\beta}=c^2\rho u\alpha.
$$
合计正好足够。这里仅对这些分配用额外下降一次。

**$p=s$。** 由 $P_i\le1$ 及 (B)，(C) 至多为
$$
 \frac{cW}{1+u}\left[1-\frac{\rho}{(1+W)V}\right]_+
 \le\frac{cWV(1+W)}{4\rho(1+u)}
 \le\frac{c^2(1+\tau)}{4(1-\rho)}u^2
 <\tfrac38 c^2u^2 .
$$
事实上 $R_i+1\ge P_i/V$。第一步用 $(1-z)_+\le1/(4z)$。之后用 $W\le\tau u\le u$，$V\le(1+\tau)u$，$\tau\le c\rho/(1-\rho)$ 和 $\rho<7/100$。

此时首步本身的势降足够。沿用原文 $b_0=c-1,\ D=b_0+e^{r_s-c}$，有 $b_0\le D\le c$ 且 $D\ge r_s$。首步增长未截断，有 $b_0u<1$。由 $\ln(1+t)\ge2t/(2+t)$，
$$
 (1+u)\ln\left(1+\frac{Du}{1-b_0u}\right)
 \ge Du+\frac{D(c-D/2)u^2}{1-(b_0-D/2)u}
 \ge r_su+\tfrac38c^2u^2 .
$$
最后一步用 $b_0\ge c/2$，分母为正且不超过 1，$D(c-D/2)\ge(c^2-1)/2\ge3c^2/8$。故 $\Delta_s\le-3c^2u^2/8$，足够支付 (C)。

三个位置均排除终势严格为正，所以切点界成立。每层按原来的点对、独立平移和首写计费递归，得到 $d_k$。参数分离针对所有正批，允许权比无界，仍未证明任意无分离条件的上界。

[有理数检查](../sim/check_separation_linear.py)按 (A)、(B) 的放松条件生成 4,500 组参数，核对 (C) 和三种位置的余量。最大批在切点前、在切点、在切点后时，实际需要额外余量的样例数依次为 1,163、1,158、0。只检查代数不等式，未把随机测试作为通用证明。

~~~sh
python -B -m sim.check_separation_linear
~~~
