# A negative answer to the iterated-logarithm question

[Chinese proof and verification notes](SHORT_LOWER.md) · [Nine questions](SECTION_51.md) · [Attribution](../NOTICE.md)

**Theorem.** For each sufficiently large capacity $k$, there is a finite distribution on inputs of a common length $m$ with $\log m=O(k^7\log k)$ for fixed-weight $k$-Component Dynamization. Each step inserts one distinct record of positive integer weight at most $m^3+1$. Even given the length and the distribution, every randomized online algorithm has a fixed input in the support on which its expected build cost divided by the offline optimum is at least
$$
 d_k-o(1),\qquad d_1=1,\quad d_j=d_{j-1}/(1-e^{-d_{j-1}}).
$$
As [derived here](K_LOWER.md), $d_k=\ln k+\ln\ln k+o(1)$. Since $\log^*m\le\log^*k+O(1)$, this rules out $O(\min\{k,\log^*m\})$, answering the [first question of Mathieu et al., §5.1](https://www.cs.ucr.edu/~neal/publication/Mathieu24Competitive.pdf#page=23). The comparison permits arbitrary overlapping families. Only newly displayed sets cost money. Reads are subject to a hard cap, with no read term in the objective.

The [SciDis manuscript, §5](https://github.com/OleSpjeldnas/scidis-discoveries/blob/8c189fd0b65ea12c058050cc675c7ad297bac36b/discoveries/randomized-k-component-dynamization-k-over-log-k/paper.md#5-limitations-and-open-questions) asks about randomization lower bounds. Our [previous distribution](K_LOWER.md) gives the recurrence above but makes early siblings tiny based on the *duration* of later ones. Here the offline witness pays for occasional consolidation. Between consolidations, it keeps old records attached to two specific host records. Their mass controls the surcharge independently of the number of future steps.

## Input family

Fix $k\ge3$, $\varepsilon=k^{-5}$, $L=k^5$, $R=8k^5$, $\lambda=k^{-(2k+12)}$, and $T=k^2$. A call $G_j(A,p)$ starts with a free singleton containing a principal of weight $A>0$ and has capacity $j$. We also use a weight symbol to denote the corresponding individual record. The parameter $p\le\varepsilon$ is the reciprocal of a positive integer.

A call with $j=1$ inserts a zero. Otherwise insert $b=pA$, then run $N$ independent children $G_{j-1}(b,p_i)$ with the same principal $b$. Let $M=k/p$, $N=\min(Z,M)$, $\Pr[Z\ge i]=(1-p)^{i-1}$, and
$$
 p_i=\lambda p\,R^{((i-1)\bmod L)-(L-1)}.
$$
Stopping coins and child contents are independent. Each group of $L$ children restarts the same sequence of scales. The online player may see the current recursive position. No signal reveals the next stopping coin in advance.

**Removing the principal.** Write $\eta_1=0$, $\eta_j=k\eta_{j-1}+3k^2\lambda\le3k^{j+1}\lambda\le\varepsilon$. Every path has new mass at most $2pA$. Without the principal, a causal $j$-slot solution costs at most $(p+\eta_j)A$. It keeps the first singleton, spending at most $\eta_j A$ on everything else in the remaining slots. Both statements hold immediately for $j=1$. Inductively the total child mass is at most $2M\lambda p b\le\varepsilon b$. Use each child's solution without its principal and attach **all** earlier child records to its first file, which stays put until that child ends. The cost after inserting $b$ is bounded by
$$
 M(\lambda p+\eta_{j-1})b + 2M^2\lambda p b \le \eta_j A.
$$
The cancellation $b=pA$ allows the child scale to be linear in $p$.

At any step after seeing its arrival but before responding, a player can take over by merging everything including the principal, retaining this file, and running the remaining-slot solution projected onto future records. Past history can be replayed causally. Total cost from this step is at most $(1+3\varepsilon)A$. Projection by intersection, removing duplicates and empty images, cannot increase the build bill since every new image requires a distinct new source.

## Online cost

Let $\alpha_1=0$ and $\alpha_j=\alpha_{j-1}+4\varepsilon+e^{-k}$. The conditional expected cost in a fresh call is at least $(1-\alpha_j)A$. The base case costs $A$. If the player rewrites $A$ at the insertion of $b$, the bound holds. Otherwise fix the prior history at the start of any child before $A$ has been rewritten. An unchanged file containing $A$ is disjoint from $b$ and all new child records. Projecting onto these records gives a feasible player with $j-1$ slots starting with just $b$.

Let $q$ be the conditional probability of the first rewrite of $A$ during this child. Simulate the projection until that step, then take over **before** using the response at that step. Induction and the takeover bound show that the expected cost strictly before that rewrite, or the full child cost if there is no rewrite, is at least $(1-\alpha_{j-1}-q(1+3\varepsilon))b$.

With at most $s$ children left including this one, define $v_s=(1-\alpha_{j-1}-4\varepsilon)(1-(1-p)^s)$. The remaining expected cost is at least $A v_s$. Indeed $v_0=0$, and the one-step lower bound is
$$
 (1-\alpha_{j-1})b+(1-p)A v_{s-1}
 +q\left(A-(1+3\varepsilon)b-(1-p)A v_{s-1}\right).
$$
The bracket is at least $-3\varepsilon b$ since $v_{s-1}\le1$. This proves the assertion by induction in $s$. At $M$ use $(1-p)^M\le e^{-k}$.

## Offline witness

Set $u_j=1/d_j$, $\beta_1=0$, $\beta_j=(1+\varepsilon)\beta_{j-1}+8\varepsilon$. The expected witness cost is at most $(u_j+\beta_j)A$. The base case is exact.

Buy if $pNu_{j-1}>1$. Merge $A,b$ immediately and use the cheap remaining-slot path above for a normalized cost at most $1+p+\eta_j$. Otherwise rent by retaining the file for $A$, writing $b$ separately, and simulating the offline child solutions in the other $j-1$ slots, including the slot for $b$.

At each group boundary except the first, pay at most $(1+\varepsilon)b$ to consolidate $b$ and all past child records into a file $B$. This can share the first step of the new group. Publish the consolidated file only if the first child response retains the virtual singleton. Otherwise directly publish the images of that response. Inside a group, take for $B$ any live host of $b$ at the end of the previous child. Inductively every such host contains all records from earlier groups.

For a child with first new record $X$, let $H$ contain all old child records outside $B$. We have $w(B\setminus\{b\})\le\varepsilon b$, and
$$
 w(H)\le 2X\sum_{\ell\ge1} R^{-\ell}\le\varepsilon X
$$
because only earlier siblings of the same group can contribute to $H$. At the bottom the whole group has zero new mass.

Throughout that child, enlarge each virtual file containing $b$ by $B$, and each containing $X$ by $H$. Apply both rules if necessary. Initial $\{b\}$ maps to $B$. Every response covers both hosts, so the old data stay covered. Unchanged files keep their images, and every new image costs at most $1+\varepsilon$ times its source. The number of files cannot increase. In particular, no surcharge depends on how long a child runs.

Given $N$, the normalized expected rent cost is at most
$$
 p+(1+\varepsilon)pN(u_{j-1}+\beta_{j-1})+(1+\varepsilon)pN/L.
$$
Use $\mathbb E[pN]\le1$ and, for $u=u_{j-1}$,
$$
 \mathbb E\min(1,pNu)
 \le\int_0^1 (1-p)^{\lfloor x/(pu)\rfloor}\,dx
 \le e^p u(1-e^{-1/u})\le u_j+2\varepsilon .
$$
The two actions with the indicated decision rule give the claimed bound.

## Common horizon and integer inputs

Insert a unit principal, followed by $T$ independent calls $G_k(1,q_i)$ with $q_i=(\varepsilon/T^2)R^{i-T}$ for $1\le i\le T$. The online argument projects away previous records at each start. The offline witness uses the same two hosts over the whole sequence as one group. Total new mass is at most $2\varepsilon/T\le\varepsilon$.

Set $D=(T^2/\varepsilon)R^{T-1}(\lambda^{-1}R^{L-1})^{k-1}$ and $m=2+T(1+kD)^{k-1}$. Every reciprocal parameter is at most $D$, so every internal call branches at most $kD$ times. A $j$-slot call has length at most $(1+kD)^{j-1}$. Thus $\log D=O(k^6\log k)$ and $\log m=O(k^7\log k)$.

Pad each input to exactly $m$ with fresh zeros. The offline witness consolidates once at cost at most $1+\varepsilon$, then handles the remaining zeros in a separate file. The public horizon is independent of all stopping coins. Replace every weight $w$ by $\lfloor m^3 w\rfloor+1$. In units of $m^3$, the comparator's extra bill is at most $km^2/m^3=k/m$. An online policy for the rounded inputs can be simulated causally on the old inputs at no greater normalized cost.

Fixing a random tape and then averaging gives the online lower bound against the same distribution. The ratio of the means guarantees a fixed input with ratio at least
$$
 \frac{1+T(1-\alpha_k)}
 {2+\varepsilon+k/m+(1+\varepsilon)T(u_k+\beta_k)}.
$$
Here $\alpha_k\le k(4\varepsilon+e^{-k})$ and $\beta_k\le8k\varepsilon e^{k\varepsilon}$. Since $T=k^2$ and $d_k=O(\ln k)$, this is at least $d_k-o(1)$.

[Finite checks](../sim/check_short_lower.py) and [Lean lemmas](../formal/README.md) cover the host map, projection, transition costs and parts of the scalar accounting. The full probabilistic construction and its asymptotic analysis are written proofs. There has been no external peer review.
