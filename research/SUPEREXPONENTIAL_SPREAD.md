# 对数重比分组与后段常数的匹配界

**PROVED · 手证。** 固定非负加性权、硬容量 $k$、只收建造费。允许空帧、非空零重批和任意重叠比较解。对手事先固定输入及终点，算法逐步观察。$P_k(W)$ 是最大、最小正批总重量之比不超过 $W$ 时的最佳期望竞争比。写 $d_1=1,\ d_j=d_{j-1}/(1-e^{-d_{j-1}})$。

沿用[指数范围证明](EXPONENTIAL_SPREAD.md) §§1–2 的重启费用 $D_k(L)$ 和 §6 的移交。这里给小区间临时增加槽位，在总重量充分大时收回。对所有充分大的 $k$，
$$
 1\le W\le(\ln k)^{k/6}\quad\Longrightarrow\quad P_k(W)=d_k.
$$
系数 $1/6$ 是**这一特定重启上界搭配单一根排程**能达到的极限，见 §4。其他重启费用或调度方法仍可能提高它。下面给出完整的初段估计。

## 1　参数与切换

令 $\lambda=\ln k,\ \ell=\ln\lambda,\ M=k\ell/3,\ L=\lceil e^{M/2}\rceil,\ D=D_k(L)$。按[指数范围证明](EXPONENTIAL_SPREAD.md) §2 式 (1) 之前对 $a_k$ 的上界（对 $L\ge1$ 一致），每个 $1\le n\le D$ 有
$$
 r=R(k-1,n),\qquad \ln(1+r)\le 5\ln L+O(\lambda^2)
 \le(5/2)M+O(\lambda^2).                                      \tag{1}
$$
应用此式不需原稿针对特定 $L$ 的后续 $k/6$ 估计。

记 $V(p,t)=\binom{p+t}{p}-1$，$R(p,n)$ 是使 $V(p,t)\ge n$ 的最小非负整数 $t$。使用[二项式日程](PASCAL.md)。
保留一槽存零重非空批，取首正重 $w_*$ 的对数为原点，将 $[-M/2,M/2]$ 逐层平分，平局向左。深度 $l$ 区间宽 $m=M/2^l$，基础容量 $h=\lfloor0.95(k-1)2^{-l}\rfloor$，叶宽 $4\ell\le m<8\ell$。取整后
$$
 (5/2)m/\ell\le h\le 3m/\ell,
$$
因为取整前是 $2.85(1-1/k)m/\ell$，且 $m/\ell\ge4$。叶数至多 $k/12$，所有节点少于 $k/6$。两子容量不超父容量。叶自首次到达启用，内部区间收到的正批数首次 $n>e^{9m/8}$ 时启用并立即停止下传，启用时回收子树槽，祖先优先。每个非根节点至多收 $e^{9m/4}$ 批。启用时按[指数范围证明](EXPONENTIAL_SPREAD.md) §3 只真实写出前缀的当前二项式布局，此后依日程建造。若使用 $p$ 槽，到停用或收回为止的总代价不超 $R(p,n)S$，$S$ 是该节点收到的全部重量。

大节点 $m>k/\lambda^2$ 用基础槽，根例外，用 $k-1$ 槽。其他为小节点。小节点启用时及之后借 $p=\lceil e^{160}m\rceil$ 槽运行，直到全局累计正重 $A_t>k^4e^{20m}U$，$U$ 是该区间右端还原的重量。届时收回借槽，改用一基础槽合并全部，以后只用这一槽。若启用时已超线直接用一槽。$A_t$ 单调，所以每节点至多一次降级。同一步先回收后分配，降级当步把截至该步的本节点记录一次全并。祖先启用时，整个已停止的子树不再接受新批。能借槽的区间满足 $A_t k^{-4}e^{-20m}\le U\le A_t e^m$，每层至多 $22+4\lambda/m$ 个，因为同层各 $U$ 的对数间距为 $m$。只对已启用且未停的节点借槽。沿各层合计，借槽总量 $O(k/\lambda^2+\lambda^2)=o(k)$，能从 $0.05(k-1)$ 个保留位置中拨出。根启用时所有下层都已结束。设前缀总重 $A$，每个降级节点的单槽费用至多 $(1+e^{9m/4})e^{9m/4}U\le2k^{-4}A$，合计不超 $k^{-3}A$。

## 2　非根成本

小节点取 $t=\lceil m/64\rceil$。因最小叶宽趋于无穷，$p/t\ge e^{160}$，所以 $V(p,t)\ge(p/t)^t-1\ge e^{9m/4}$。其整棵子树的二项式代价不超
$$
 F(m)S=(m/32+O(1+\ln m))S .
$$
这里同层节点输入不交，沿深度宽度减半。非根大节点取 $t=\lceil h e^{(23/10)m/h}\rceil$。有 $V(h,t)\ge(t/h)^h-1\ge e^{9m/4}$。由 $h$ 上下界，任一大节点子树内包括小节点在内的全部**非根**二项式代价合计至多
$$
 O(m\lambda^{23/25}/\ell)S .
$$
这里用 $\lambda^{23/25}/\ell\to\infty$，小节点代价也受同一上界控制。

只在已启用且无已启用祖先的节点投影离线解，输入不交，总投影费用不超原费用。单个投影代价 $O\ge S$。按批重抽样，令 $Z$ 为所抽批次内正记录最少写入次数，$O/S\ge\mathbb E Z,\ \Pr[Z\le u]\le e^m V(k,u)/n$。叶子直接用 $F(m)=O(\ell)$。小节点非叶有 $n>e^{9m/8}$，取 $u=\lfloor m/(16\ln(k+1))\rfloor$。由 $V(k,u)\le(k+1)^u$ 得
$$
 O/S\ge (1-e^{-m/16})(u+1)\ge (1-o(1))m/(16\lambda).
$$
故小节点整棵子树倍率不超 $(1/2+o(1))\lambda$。大节点取 $u=\lfloor m/(24\ell)\rfloor$，有
$$
 \ln(V(k,u)+1)\le (m/(24\ell))\ln(e(1+24\ell\lambda^2))<m/10 .
$$
因此 $O/S\ge (1-e^{-m/40})(u+1)=\Omega(m/\ell)$，大节点子树非根倍率 $O(\lambda^{23/25})=o(\lambda)$。

## 3　全局根

根启用时 $n>e^{9M/8}$。此时可用真实正重比上界 $e^{M/2}$，即
$\Pr[Z\le v]\le e^{M/2}V(k,v)/n$。由二项式上界知 $\ln(r/k)\ge9M/(8k)-O(1)$。由体积乘积得
$$
 Q=\ln\frac{V(k-1,r-1)+1}{V(k,v)+1}
 \ge(k-1)\ln\frac{r}{k+v}-\ln(1+v/k).
$$

若 $r\le k\lambda^3$，取 $v=\lfloor r/\sqrt\lambda\rfloor$。当 $r\le k\sqrt\lambda$ 时 $Q\ge 9M/8-O(k)$；更大时有 $Q\ge(k-1)(\ell/2-\ln 2)-O(\ell)$。两者均超过 $M/2+\ln 2$，由 $V(k-1,r-1)<n$ 得 $O\ge(v+1)S/2$。根自身倍率 $O(\sqrt\lambda)$。

若 $r>k\lambda^3$，取 $v=\lfloor r/(\lambda+1)\rfloor$，则
$$
 \ln\frac r{k+v}\ge \ln(\lambda+1)-\ln(1+(\lambda+1)/\lambda^3)
 \ge\ell+1/(2\lambda).
$$
按式 (1) 有 $Q\ge(k-1)(\ell+1/(2\lambda))-(5/2)M-O(\lambda^2)> M/2+3\ell$，其中 $k\ell=3M$。故 $O\ge(1-\lambda^{-3})(v+1)S$，根自身倍率至多 $(\lambda+1)/(1-\lambda^{-3})=\lambda+1+o(1)$。真后代二项式费用合计 $O(k\lambda^{23/25})S$，而 $O/S=\Omega(k\lambda^2)$，其额外倍率仅 $o(1)$。

两段合计再计入降级成本，初段每个前缀倍率至多 $\lambda+1+o(1)\le d_k-2$，最后一步用[指数范围证明](EXPONENTIAL_SPREAD.md) §5 的 $d_k\ge\lambda+\ln(\lambda+0.28)$。按该文 §6 移交即可。下界取[等正重与零重非空批](EQUAL_POSITIVE.md)。该证明没有给出新的显式起始容量。临时借槽中用到的常数使其仅适合作渐近估计。

## 4　同一 $D$ 和保留零槽的单一根排程的障碍

设固定 $c>1/6$，$W=\lambda^{ck},\ L=\lceil W\rceil,\ n=D_k(L)$。仍取[指数范围证明](EXPONENTIAL_SPREAD.md) §1 定义的 $D$。由[大容量证明](LARGE_SPREAD.md) 式 (4)，有 $LB\ge L^{2j+2}$，特别是 $D_4\ge L^{10}$。后续 $D_j\ge D_{j-1}^{(j-2)/(j-3)}$，得到 $\ln n\ge 5(k-2)\ln L$。令 $H=\lceil n\lambda^3/W\rceil$，前 $H$ 批重量均为 1，余下每批重量 $1/W$，每批一条记录，无零重批。

考虑到第 $H$ 批前已启用根，随后直至第 $n$ 批仍按 $k-1$ 槽二项式日程运行的算法，包括本页初段直接扩大 $L$ 的做法。根日程从第一个正批模拟，真实写出启用布局后依日程继续。在第 $H$ 批后，每次 $R(k-1,\cdot)$ 增加都全并。记 $r=R(k-1,n)$，在线成本至少
$$
 H(r-R(k-1,H)).
$$
离线前 $H$ 批用全 $k$ 槽，随后压为一件并留存，余下批用 $k-1$ 槽，成本至多
$$
 H(R(k,H)+1)+nr/W.
$$
由 $\binom{d+s}{d}\le(e(1+s/d))^d$ 和 $\binom{d+s}{d}\ge(s/d)^d$ 可知在此处 $d\in\{k-1,k\},x\in\{H,n\}$ 时 $R(d,x)=\Theta(d x^{1/d})$，常数统一。所以
$$
 R(k-1,H)=o(r),\qquad
 \frac r{R(k,H)}=\Omega\left(\exp\left(\frac{\ln n}{k(k-1)}+\frac{\ln(n/H)}{k}\right)\right)
 =\Omega(\lambda^{6c}).
$$
最后一步只用 $\ln n\ge5(k-2)\ln L$ 及 $\ln(n/H)=\ln W-3\ell+o(1)$。因此比值至少 $\Omega(\min(\lambda^{6c},\lambda^3))=\omega(\lambda)$，而 $d_k=O(\lambda)$（由 $d_{i+1}-d_i=d_i/(e^{d_i}-1)\le1$ 和 $e^{d_{i+1}}-e^{d_i}=O(d_i)=O(i)$）。此障碍依赖上文给定的 $D$ 和始终少一槽的根排程。若更换后段常数、提前移交或修改根算法，不能据此推断原问题存在相同下界。
