# 随容量增长的权比系数

**PROVED · 手证。** 固定非负加性记录权重，硬容量 $k$，每帧只收新建文件的建造费用。允许零重非空批、空帧和重叠覆盖。输入与终点在抽取随机位之前固定。$W$ 为正批总重量的最大最小比，$P_k(W)$ 为权比不超过 $W$ 时的最优随机期望竞争比。令
$$
 \lambda=\ln k,\qquad \ell=\ln\lambda,\qquad
 d_1=1,\qquad d_j=d_{j-1}/(1-e^{-d_{j-1}}).
$$
所有充分大的 $k$ 均有
$$
 \boxed{\quad \ln W\le k\ell(\ln\ell-64)
  \quad\Longrightarrow\quad P_k(W)=d_k .\quad}                 \tag{1}
$$
所以对任意固定 $0<\epsilon<1$，可取 $\ln W\le(1-\epsilon)k\ell\ln\ell$。常数 64 是保守的渐近界。这个范围只在极大的 $k$ 才能使用，小容量请看[七件及以下](SEVEN_SLOTS.md)和[有限门槛](EXPONENTIAL_SPREAD.md)。本页没有消除权比条件，也不处理 Min-Sum 的读取费。

下界沿用[等正重构造](EQUAL_POSITIVE.md)。上界仅需改进[多层分块](MULTILEVEL.md)的初段。取 $b=\ln\ell-64,\ L=\lceil\lambda^{bk}\rceil$，则 $L\le k^k$。在正批数至多 $k^{40k}$ 的每个前缀，将给出费用至多 $(\lambda/2)\operatorname{OPT}_k$ 的确定性算法。由 $d_k\sim\lambda$ 及[翻倍衔接引理](DOUBLING_DISCOUNT.md)，这足够得到 (1)，不需要知道未来的最小批重。

原先的分块深度只依赖固定的 $b$。若深度随 $k$ 增长，逐层乘上常数会使估计失效。我们给两种参考不同的切换条件，并让每层分得的槽数随深度增加。

## 1　偏向递归参考的切换

在一个区间内，两个参考均以空布局开始，分别维护所有已到材料的分割。记截至当前帧的两个累计费用为 $A_t,B_t$，质量为 $M_t$。费用只增不减，$M_t\le\min(A_t,B_t)$。先模拟两者的本步，随后决定写哪一个布局。固定 $0<\alpha\le1$，初始准备跟随 $B$。

* 正跟随 $B$ 时，若 $B_t>2A_t/\alpha$ 就改为 $A$。
* 正跟随 $A$ 时，若 $A_t>\alpha B_t$ 就改为 $B$。

每步至多切换一次。切换帧直接写新参考的当前快照，费用至多 $M_t$，其余帧沿用参考本身的操作。对每个前缀末帧 $n$，有
$$
 \mathrm{cost}\le\min\big\{(2/\alpha+5)A_n,\ (1+4\alpha)B_n\big\}.       \tag{2}
$$

证明时用下列四项分账。

1. 选择 $B$ 的所有步，包括从 $A$ 切回 $B$ 的步，计入 $B$ 在那些步的增量。合计不超 $B_n$，也不超 $2A_n/\alpha$，后者看最后一次选 $B$ 的步即可。
2. 在 $A$ 上未切换的步，$A$ 的增量合计不超 $A_n$，由最后一次这样的选择还知不超 $\alpha B_n$。
3. 每次从 $B$ 切到 $A$ 都按 $A_t$ 支付快照。相邻两次此类切换之间曾有 $A_s>\alpha B_s$，而上次切到 $A$ 时有 $B>2A/\alpha$。因此这些 $A_t$ 逐次超过前值两倍，合计至多 $2A_n$。由最后一次还有合计至多 $\alpha B_n$。
4. 从 $A$ 切到 $B$ 时，第 1 项已付当帧新批，重建额外开销至多 $M_{t-1}\le A_{t-1}\le\alpha B_{t-1}$。同理，这些步的 $B_t$ 逐次超过前值两倍。合计额外开销不超 $2\alpha B_n$，也不超 $2A_n$，后者利用最后一次切回时 $\alpha B_t<A_t$。

这给出 (2)。切换只需要元数据模拟和按分割重建。两个参考允许不同的未来操作，每帧只须实际写入一个布局。

## 2　各层参数

沿用[分块稿 §§2–4](MULTILEVEL.md)的非降 $T_i$、分期方式和条件
$$
 0\le\ln(T_i/k)\le F,\qquad
 \ln(A_i/w_{\min,i})\le k\ln(T_i/k)+b k\ell+O(k).              \tag{3}
$$
这里 $A_i$ 恢复为子输入的前缀总重，$F=40\lambda+2$ 或 $0$，$O(k)$ 的常数独立于 $b$。用 $R$ 表示层数，$V(h,t)=\binom{h+t}h-1$ 和 $R(h,n)$ 仍为二项式体积和半径。取
$$
 U=10^{13},\quad D=10^6,\quad
 R=\left\lfloor(\ell/(3U))^{1/8}\right\rfloor,\quad
 H_j=\left\lfloor Uk j^8/\ell\right\rfloor,\quad h_j=H_j-H_{j-1}.
$$
此处 $H_0=0$，$H_R\le k/3$。第 $j$ 层为其闭合块日程留 $h_j$ 槽，内部可用 $q_j=k-r-1-H_j$ 槽，$r$ 为外部预留。令
$$
 \begin{aligned}
 \delta_j&=\frac1{8j^2}+\frac{4\ln\ell}{\ell},&
 e_j&=a_{j-1}+1-\delta_j,\\
 a_0&=0,& a_j&=a_{j-1}+(1-2\delta_j)\frac{h_j}{H_j},\\
 \alpha_j&=1/(4j^2),&
 g_j&=
 \begin{cases}
   \lfloor D k j^4/\lambda\rfloor & F=40\lambda+2,\\
   \lfloor k/\lambda^{1/60}\rfloor & F=0 .
 \end{cases}
 \end{aligned}                                               \tag{4}
$$
下文只需 $r=o(k)$、$r+1\le g_j$，实际取值在 §5 给出。显然 $\max_j g_j=o(k)$。

有两条参数估计。首先，$H_j a_j-H_{j-1}a_{j-1}=h_j(e_j-\delta_j)$，所以
$$
 \sum_{i=1}^j h_i e_i= H_j a_j+\sum_{i=1}^j h_i\delta_i
  \ge H_j(a_j+\delta_j).                                     \tag{5}
$$
其次，
$$
 a_R=O(\ln\ell),\qquad a_R\ge b+1.                           \tag{6}
$$
确实，去掉向下取整，$h_j/H_j$ 变为 $1-(1-1/j)^8$。各项误差至多 $O(\ell/(Uk j^8))$，总和 $o(1)$。上界用 $8/j$。下界仅取 $j\ge8$，由二阶泰勒界有
$$
 \sum_{j=8}^R \left[1-(1-1/j)^8\right]
 \ge 8\ln(R+1)-8\sum_{i=1}^7\frac1i-28\sum_{j=8}^\infty\frac1{j^2}
 \ge \ln\ell-\ln(3U)-25 .
$$
从中扣除 $\sum 2\delta_j h_j/H_j$ 至多 $\sum 1/(4j^2)+O((\ln\ell)^2/\ell)<1$，故 (6) 有余量。

## 3　块重量估计与终层

每当总重或 $T_i$ 相比期首翻倍就开始新期，期首冻结此前的子输入为一件。分块、闭合和终止批的规则同[分块稿 §3](MULTILEVEL.md)，只作以下替换。期首总重和参数写作 $A_0,T$，$x=\ln(T/k)$。使用
$$
 N_j=V(h_j,\lceil T\lambda^{e_j}\rceil),\qquad
 M_j=\prod_{i=1}^j N_i,\quad M_0=1,\qquad
 P_j=2A_0/M_j .
$$
每个第 $j$ 层内部以 (2) 组合两个参考。$A$ 取 $q_j$ 槽[超限推进](AUGMENTATION.md)，$B$ 取下一层递归，在末层改为 $q_R$ 槽二项式日程。组合参数为 $\alpha_j$。期首重和参数均已知，所有块按质量闭合，模拟分割可在切换帧整批重建。容量为 $r+1+H_j+q_j=k$。

由二项式下界与 (5)，
$$
 \ln M_j\ge H_j(x+(a_j+\delta_j)\ell).
$$
第 $R$ 层一个非空内部若有 $m'$ 批，则用其末帧的 (3) 和 $T_i<2T$ 得
$$
 \ln m'\le(k-H_R)x+\big(bk-H_R(a_R+\delta_R)\big)\ell+O(k)
       \le q_R(x+a_R\ell).                                    \tag{7}
$$
最后只需 $(r+1)(x+a_R\ell)+O(k)\le k(a_R-b)\ell$。高费用参考取 $r=1$，低费用参考有 $x=0$ 且 $r=O(k/\lambda^{1/40})$，两者都由 (6) 满足。所以第 $R$ 层直接日程的每批写入次数不超 $\lceil T\lambda^{a_R}\rceil$。

沿用[分块稿 §4](MULTILEVEL.md)的整期后缀路径。若一块内部从开始之前到最后一帧仍保留至少 $H_j+2g_j$ 件，称为好块。其余称坏块。设
$$
 u_j=\lfloor T\lambda^{a_j}\rfloor,\qquad
 Y_j=V(H_j+2g_j,u_j),\qquad
 O_0=\operatorname{OPT}_k(\text{本期}).
$$
同父段的前一完整块提供代表记录，按全期块序号奇偶抽帧，故与该稿式 (6) 完全相同，坏块数不超 $M_{j-1}+2Y_j+O_0/(P_j u_j)$。不同层的 $h_j,g_j$ 只改变该层阈值，不改变同层投影证明。

令 $d=H_j+2g_j$。由 $V(d,u)+1\le(e(1+u/d))^d$，
$$
 \ln(Y_j/M_j)\le 2g_j(x+a_j\ell)-\delta_j H_j\ell
                    +d\ln(2ek/d)
              \le -\delta_j H_j\ell/2.                         \tag{8}
$$
为明确这里的一致性，$g_j/H_j=o(1)$，$k/H_j=O(\ell)$，且 $\min_j\delta_j\ell\ge\ell/(8R^2)\gg\ln\ell$。因此最后的熵项为 $o(\delta_j H_j\ell)$。当 $F=40\lambda+2$ 时，第一项至多 $86Dkj^4$，而 $\delta_j H_j\ell\ge Uk j^6/16$。前者小于后者四分之一。当 $F=0$ 时，第一项为 $o(k)$。又 $h_j\ge Uk/(2\ell)$，$e_j\ge1/2$，所以 $M_{j-1}/M_j\le e^{-Uk/4}$。以 $P_j$ 乘坏块数，得每层坏块内部的总重
$$
 B_j\le O(A_0 e^{-k})+O_0/u_j .                               \tag{9}
$$

## 4　费用逐层相加

对好块从 (2) 取 $A$ 项并停止向下展开，对坏块取 $B$ 项继续展开。每项所经过的祖先放大率之积不超过
$$
 \prod_{j\ge1}(1+4\alpha_j)\le\exp\left(\sum_{j\ge1}1/j^2\right)< e^2.
$$
对第 $j$ 层好块，由 $r+1\le g_j$ 可知离线内部至多用 $q_j-g_j$ 件。按同层不重叠投影及超限推进界，好块项加起来至多
$$
 e^2 O_0\sum_{j=1}^R (8j^2+5)\frac{4(q_j+1)}{g_j+1}.
$$
高费用参考中这至多 $208 e^2\lambda O_0/D$，因 $8j^2+5\le13j^2$，$\sum j^{-2}<2$。低费用参考中是 $O(R^3\lambda^{1/60})O_0=o(\lambda)O_0$。

第一层日程费用至多 $2 A_0\lceil T\lambda^{1-\delta_1}\rceil=O(\lambda^{7/8} A_0 T)$。对第 $j$ 层坏块，下一层日程总费用在乘祖先放大率之前至多
$$
 B_j\lceil T\lambda^{e_{j+1}}\rceil
 \le O(A_0T e^{-k/2})+O(\lambda^{1-\delta_{j+1}})O_0 .
$$
这里用了 (9)、$u_j\ge T\lambda^{a_j}/2$ 与 $(1+a_R)\ell=o(k)$。终层直接日程用 (7)，同样至多 $O(A_0T e^{-k/2})+O(O_0)$。由于 $\lambda^{-\delta_j}\le\ell^{-4}$ 且 $R=O(\ell^{1/8})$，所有这些 $O_0$ 项合计是 $o(\lambda)O_0$。

每期的 $A_0T$ 相比上一期至少翻倍，各期离线价之和不超子输入离线价 $O(X)$。连同期首冻结，对完整子输入 $X$ 得
$$
 \mathrm{cost}(X)\le O(\lambda^{7/8} A_n T_n)
 +\left(\mathbf1_{\{F>0\}}\frac{208 e^2}{D}+o(1)\right)\lambda O(X).
                                                                  \tag{10}
$$

## 5　回到全局正批序列

使用[分块稿 §6](MULTILEVEL.md)的两套总参考，保留一槽免费存放全部零重批。设正批总重为 $A$，仅正批的离线价为 $O$。以下只需验证换了 $b$ 后各项仍一致。

* $O\ge kA$ 时，用 $r=1$ 和 $T_i=\max\{k,R(k,\lfloor A_i/(2Lw_{\min,i})\rfloor)\}$。正批数不超 $k^{40k}$，所以 $F=40\lambda+2$ 足够。由 $A_i/w_{\min,i}\le 2L(V(k,T_i)+1)$ 及 $\ln L\le bk\ell+\ln 2$，得到 (3)，其中误差是绝对的 $O(k)$。$A T_n\le kA+2O\le3O$，故 (10) 至多 $(208 e^2/D+o(1))\lambda O$。
* $O\le kA$ 时，仍按重量翻倍分出大重量档，使用 $m=k/\lambda^{1/20}$，$p=\lceil\lambda^{1/40}\rceil$。这部分的首写、冻结及同档合并一共 $O(\lambda/\ell)O$。轻批跨期连续分块，$F=0,\ T_i=k,\ r=2+p\lceil m\rceil=O(k/\lambda^{1/40})$，故 $r+1\le g_j$。由 $A/w_{\min}\le 2L V(k,2k)$ 仍有 (3)。对轻批序列 $X$，用 $u=\lfloor k/\lambda^{1/10}\rfloor$ 和 $\ln(V(k,u)+1)=o(m)$ 得
$$
 k A(X)\le 2k A e^{-m/2}+kO/u
 \le o(A)+O(\lambda^{1/10})O.
$$
故 (10) 的第一项为 $O(\lambda^{39/40})O=o(\lambda)O$，其余也是 $o(\lambda)O$。

实际不需要知道哪一类费用成立。两参考同帧并行模拟，在最外层用一次对称的 8 倍切换。总乘数至多
$$
 \left(\frac{8\cdot208 e^2}{10^6}+o(1)\right)\lambda
 <\lambda/2
$$
对充分大的 $k$ 成立。投影回全部输入的离线解只会提高比较预算。由初段衔接引理得到 (1)。

## 6　独立计算的范围

[切换检查](../sim/check_biased.py)按整数费用模拟两个参考，每次切换都按重建全部已到材料计费。程序对 187,328 条费用序列的 1,154,304 个前缀核对式 (2)，包括强制连续切换 40 次的样本，并用有理数核对证明中固定的常数放缩。[分块检查](../sim/check_nested.py)另核对持存件与奇偶抽帧。[另一套格点检查](../sim/check_biased_grid.py)把两个参考的累计费当成任意非降序列。每格计算到达该费用对且分别持有两种布局时的最坏总支出，利用四张前缀最大值表覆盖所有更小的前驱费用对。切换到 $A$ 允许花整个 $A_t$，切回 $B$ 允许花 $A_{t-1}+B_t-B_{t-1}$。10 组参数共 6,121,000 个费用对。上述程序不用于设定“充分大”的门槛。

~~~sh
python -B -m sim.check_biased
python -B -m sim.check_biased_grid
~~~
