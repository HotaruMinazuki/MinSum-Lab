# 用较少的筛查负载保留较长的原表

**PROVED · 手证。** [论文 §5.1 第 7 问](../../research/SECTION_51.md)的 General Min-Sum 存在确定性在线算法。对任意有限输入前缀和任意一般覆盖比较路径，若比较方建造费、读取费为 $B,R$，则
$$
 \boxed{\mathrm{ALG}\le C_B B+C_R R,\qquad C_B<8.463058,\quad C_R<8.463144 .}
$$
没有加法项。允许空步、拆分、重叠及重建。完整价表只需 R1、R3。有 R2 时，前 $m$ 个非空批共用 $O(m\log(m+1))$ 次整批区间询价，允许绝对误差 $2^{-17}$。空步不询价。本结果改进[退池结算](SALVAGE.md)的 8.52。最优比仍未确定。

同一个被取消的块以后可能恢复。保留标记时若只计它的 $5/6$，下一步筛查会更容易通过。但恢复后，比较方此前支付的那笔钱也可能只够 $5/6$。下面给每次恢复单独留一笔钱，并证明它一定来自同一次切分。

## 1　算法

使用[退池结算](SALVAGE.md)的算法、[整块恢复](RESTORE.md)的原表和[边界件续发](CARRY.md)的调度器。令
$$
 \begin{gathered}
 \lambda=4.277,\quad\beta=2.415,\quad M=\lambda/\beta,\quad
 L=\lambda+\beta+M,\qquad A=L/\lambda,\\
 \kappa=2.14,\quad \alpha=1.554,\quad \gamma=5/6,\qquad
 \delta=\epsilon=2^{-16},\qquad J=(1+A-\alpha)/(\kappa-1).
 \end{gathered}
$$
下列不等式可直接用分数代入。调度器仍用 $a=\beta-2,b=\beta-1,C=0.61$，有 $0<a<1,M>1,1-a\le ab,(1/b-a)M\le C\le\beta/(\beta+1)$，另有
$$
 \begin{gathered}
 1<\gamma\alpha<\alpha<\min(A\gamma,\kappa),\qquad
 \alpha\le\kappa-1+1/\beta,\\
 J(\gamma\alpha-1)\le A-\alpha,\qquad
 (A+J)(1-\gamma)\le 1/\alpha .                                  \tag{1}
 \end{gathered}
$$

与上一版的在线行为只有参数和负载不同。

* 每帧开始，普通块用全部冻结价。暂存包仍在原块起点保留至多 $\alpha q$ 个价格单位的原服务，$q$ 为包的冻结价。每份标记只以原价的 $\gamma$ 倍参加筛查。
* 若从包内切开，将此前各完整标记恢复为原文件中的普通块。在**同一帧剩余的筛查中**这些块仍按 $\gamma$ 计负载。此规则也适用于同帧再取消又恢复的块。下一帧开始，所有普通块再恢复全价负载。
* 触发时仍取原价的一段前缀，仍保留老池并退出所有更年轻的池。包物化、预约兑现、接管与正常续发规则均不变。下文按折扣计算的服务只用于证明，实际表长、文件和预约都用原值。

记 $D$ 为本次命中在最老池 $H$ 中新取消的普通价，$y$ 为退池普通价，$W_0,W_y$ 分别为 $H$ 旧包和退池旧包的标记原价，$z$ 为所有被取代的包的原冻结价之和。$l$ 为这次切分恢复的原价，$q$ 为新包报价，$W$ 为其标记原价。普通块价格即使在本帧打过折，右侧仍可用其原价上界化。因此
$$
 \kappa q<D+y+\gamma(W_0-l+W_y),\qquad
 W=\min(\alpha q,D+W_0-l),\qquad W_0+W_y\le\alpha z.             \tag{2}
$$

**询价数。** 任何位置的负载在同一帧内不增。被替换的后缀触发前负载大于 $\kappa q$，替换后至多为 $\gamma\alpha q$。故[分组询价](RESTORE.md)对未处理负载仍有固定收缩因子。帧间用普通原价加 $\alpha$ 倍未释放包价作上界。由 (2)，一次替换使这个量减少 $D+y-l+\alpha z-\alpha q>(\kappa-\alpha)q$，包释放也不增。因此恢复全价之后仍受历次非空批首价和控制。询价数和筛查后的旧后缀负载界保持成立。

## 2　哪些服务少收了款

沿用[退池结算](SALVAGE.md)的记号。$H_0,H_1$ 是首发和普通续发的长度。$X$ 是释放的包按原规则匹配的价格，$E$ 和 $F$ 分别是退池普通块中已走完和未走完的价格。令 $\Lambda=\sum l$，每次恢复都计入，即使同一块被恢复很多次。

对于一笔普通续发，若原发放与这次续发之间曾恢复过该来源，过去的切点可能只记了打折后的负载。这样的来源合计至多 $\Lambda$ 个价格单位。确切地，记两次发放的帧为 $i,j$，只须考虑恢复帧 $t$ 满足 $i<t\le j$ 的情形。同帧先完成全部筛查才会发放。将一个这样的来源收在它发放后第一次恢复的表段上。每次恢复的都是整块原表，该段在续发后就有新编号。不同续发不能占用同一次恢复的同一表段。

令 $D_*$ 是上述普通续发来源**少收的价款**，有
$$
                    0\le D_*\le(1-\gamma)\Lambda .              \tag{3}
$$
对这些来源、所有匹配来源以及退池的已完成来源，都只取执行区间最前面的 $\gamma$ 比例。其余普通续发取整个区间。如果一笔普通来源从未在这段时间恢复过，却在以前的筛查后留下标记，那么它不可能作为同一原块的普通服务再续发。未释放包的首发是独立的新编号。因此应当取全价的续发在相关的每个切点都能找到足额负载。

取短区间保留了[切点与读费不重叠](SALVAGE.md)的性质。尤其对于同一普通块的多个部分，在任何切点需要折扣时，每份至多取自身的 $\gamma$ 倍。它们的总额不超过该块在该点保留的折扣负载。退池已完成来源仍在当前帧切点之前结束。于是以 $B_0$ 记首批价之和、$\bar B$ 记带误差余量的建造预算，
$$
 \lambda H_1-D_*+\gamma(X+E)
 \le[\kappa(1+\epsilon)+\epsilon]\bar B+\lambda R,
 \qquad B_0\le\bar B\le B+\delta R.                              \tag{4}
$$

## 3　一次恢复由谁支付

令 $p\le\min(q,y+z)$ 为临时物化费，$o=y+z-p$。每次建立新包都满足
$$
          W+W_y+o+y/\beta\ \ge\ \alpha q+l/\alpha.               \tag{5}
$$
分两种情形。

* 若 $W<\alpha q$，用 (2) 有 $W+W_y>\kappa q-y$。还可证
$$
 \frac{p-y}{\beta}\le z-l/\alpha .
$$
若 $l=0$，只用 $p\le y+z$ 即可。若 $l>0$，起点在旧包内部，因而 $D=0,\ W=W_0-l$。此时 $z-l/\alpha\ge(W+W_y)/\alpha$。当 $p>y$，(2) 给出 $W+W_y>(\kappa q-y)/\gamma>p-y$，再用 $\alpha<\beta$ 即可。当 $p\le y$，不等式显然成立。故
$$
 p-y/\beta=(1-1/\beta)p+(p-y)/\beta\le (1-1/\beta)q+z-l/\alpha.
$$
结合 $\alpha\le\kappa-1+1/\beta$ 得 (5)。
* 若 $W=\alpha q$，只要考虑 $l>0$。此时 $D=0$，$W_0\ge W+l$，故 $z\ge q+l/\alpha$，从而 $o\ge l/\alpha$。

尤其，除了 $W$ 以外的三项之和总是至少 $l/\alpha$。即使新包又被取代，恢复费也不会丢失。

## 4　消去重复项

记 $P,Z,O$ 为所有事件的 $q,z,o$ 之和，$I$ 为仍在手的包价。写 $Y=E+F$，$T=\sum(D+y-l)$，$U=T-Y-\lambda\Delta$，其中 $\Delta$ 是预约实际兑现时的损失。净取消给出
$$
 U\ge0,\quad T\le\lambda H_0=B_0+P-Z-I .
$$
对 (2) 求和，注意全价恢复与折扣负载之差，
$$
 (\kappa-1)P\le B_0+(\gamma\alpha-1)Z+(1-\gamma)\Lambda.        \tag{6}
$$
把 (5) 用于最终未被取代的包，其他事件只取恢复费。$W_y$ 总属于 $U$。在手包的标记至多 $\alpha I$。释放包中尚未走完的标记也属于 $U$，其余部分若价格为 $x$，有 $x\le\alpha q$，由 $A\gamma\ge\alpha>1$ 可知 $x\le A\gamma\min(x,q)$。故同[退池结算 §3](SALVAGE.md)，
$$
 \alpha(P-Z)+\Lambda/\alpha
       \le U+O+A\gamma X+\alpha I+Y/\beta.                       \tag{7}
$$
原账本及退池未来段的余额给出
$$
 \mathrm{ALG}\le (1+A)(B_0+P)-AZ-(1+A)I-U-O-F/\beta+LH_1 .
$$
代入 (7)，用 $E/\beta\le A\gamma E$，令 $G=\lambda H_1-D_*+\gamma(X+E)$。由 (3)、(6)，
$$
 \begin{aligned}
 \mathrm{ALG}
 &\le (1+A)B_0+(1+A-\alpha)P-(A-\alpha)Z
        +AG+AD_*-\Lambda/\alpha\\
 &\le (1+A+J)B_0+AG+[J(\gamma\alpha-1)-(A-\alpha)]Z\\
 &\quad +[(A+J)(1-\gamma)-1/\alpha]\Lambda .
 \end{aligned}
$$
最后两个系数由 (1) 非正。(4) 随即给出
$$
 C_B=1+A+J+A[\kappa(1+\epsilon)+\epsilon],\qquad C_R=L+\delta C_B .
$$
全部论证按任意有限事件前缀成立，调度的有限性由原有的[正价格下限与重排证明](PREFIX.md)保证。

## 5　复算

[实现](thin.py)按每次恢复的原块编号和帧号核算折扣。[逐路径检查](check_carry.py)对应[有理数记录](thin.json)，有 1,667 组、13,801 帧、6,979 条比较路径，含 604 次完整覆盖动态规划对照。

特别检查了这样的路径，以 $\lambda$ 为单位，依次为 $(7),(7,24),(7,0.5,1.5)$，此后价格不变并给 15 个纯查询。第三天整段先被暂存，随后在第二块起点重新切开，第一块恢复。若比较方于这一天全并，第一块在该切点只有 $7\times5/6$ 的负载。它以后要续发的一段长 6，直接收全价会超过负载。程序核对这段只计 5，且少收的 1 已被恢复费覆盖。

[逐事件测试](audit_lazy.py)还对照了跳跃与逐轮执行，合计 2,800 组、43,266 帧、36,827 笔来源，有 807 次包内切开、1,114 次整块恢复，207 笔普通续发实际使用了折扣。压力组含比定理更宽的筛查容差。一般结论依据手证，未做端到端 Lean 形式化。

~~~powershell
python -B -m decline.general.check_carry --thin
python -B -m decline.general.audit_lazy 2800 --thin
~~~
