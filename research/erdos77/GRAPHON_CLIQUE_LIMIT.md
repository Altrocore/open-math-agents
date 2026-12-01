# The monochromatic clique-density limit for every fixed graphon

Let $W:[0,1]^2\to[0,1]$ be a symmetric measurable function, put $e_t=\binom t2$, and write $a_t(U)=t(K_t,U)$. This is the expected product of $U(x_i,x_j)$ over all pairs of $t$ independent uniform points. Write $p_t(W)=a_t(W)+a_t(1-W)$. For any one color $U$ define

$$
D_s(U)=\operatorname*{ess\,sup}_{x_1,\ldots,x_s}
\left(\prod_{i<j} U(x_i,x_j)\right)^{1/e_s},\qquad
D_\infty(U)=\inf_{s\ge2}D_s(U).
$$

**Theorem.** For every fixed graphon $W$, including those taking the values zero and one,

$$
\lim_{t\to\infty}p_t(W)^{1/e_t}
=\max\{D_\infty(W),D_\infty(1-W)\}.
\tag{1}
$$

If the right-hand side is less than one, each color separately satisfies $\lim_t a_t(U)^{1/e_t}=D_\infty(U)$.

## An upper bound from finite tuples

The sequence $D_s(U)$ decreases weakly. For an $(s+1)$-tuple, the geometric mean of the normalized products on its $s+1$ different $s$-subtuples equals its own normalized product. Each edge occurs in $s-1$ subtuples, and the identity also holds when a factor vanishes. Almost surely each subtuple has normalized product at most $D_s(U)$. Since $a_t(U)^{1/e_t}\le D_t(U)$, it follows that

$$
\limsup_{t\to\infty}a_t(U)^{1/e_t}\le D_\infty(U).
\tag{2}
$$

## Duplicating a tuple with positive cross probabilities

Suppose, for this section, that the interval has a countable measurable partition up to a null set, and $U\ge\eta$ almost everywhere on the square of every part, with the same $\eta>0$ for all parts. The values between different parts may be zero. For every $s\ge2$ we claim

$$
\liminf_{t\to\infty}a_t(U)^{1/e_t}
\ \ge\ \eta^{1/s}D_s(U)^{(s-1)/s}.
\tag{3}
$$

Fix $s$ and a tuple of distinct points $x_i$ which are density points of their respective parts and whose off-diagonal pairs are Lebesgue points of $U$. These conditions hold almost everywhere. Write $u_{ij}=U(x_i,x_j)$. A zero product gives a trivial tuple bound, so take all $u_{ij}>0$ and fix numbers $0<b_{ij}<u_{ij}$.

Choose a packet size $L\ge1$. Around each $x_i$ take a small interval intersected with its part, giving disjoint sets $A_i$ of positive measure. Differentiation lets us ensure that for independent uniform $y_i\in A_i$, $y_j\in A_j$,

$$
\Pr\big[U(y_i,y_j)<b_{ij}\big]\le \frac{1}{4e_s L^2}\qquad(i<j).
$$

The measures of the $A_i$ may depend on $s,L$, the tuple, and the thresholds. The set for each choice is fixed for all subsequent sample sizes.

On side $i$ sample $N$ independent packets, each containing $L$ independent uniform points in $A_i$. All samples on distinct sides are independent. Draw an edge between a packet on side $i$ and one on side $j$ exactly when all $L^2$ cross values of $U$ are at least $b_{ij}$. There are no edges within a side. A fixed transversal of $s$ packets fails to form a clique with probability at most $1/4$, by the union bound. By Markov's inequality, with probability at least $1/2$ the packet graph contains at least $N^s/2$ copies of $K_s$.

Nikiforov's theorem gives a constant $\gamma_s>0$ such that for all large $N$ this graph contains a complete $s$-partite subgraph with at least $\lfloor\gamma_s\log N\rfloor$ packets on each side. Indeed the graph has $sN$ vertices and clique count at least $(sN)^s/(2s^s)$. Each class of the resulting blowup lies in its own original side, up to permutation. Vertices in different blowup classes are adjacent, so those classes use disjoint nonempty sets of side labels, and there are just $s$ labels. [Nikiforov, *Graphs with many $r$-cliques have large complete $r$-partite subgraphs*](https://arxiv.org/abs/math/0703554)

For each large $m$ take $N=\lceil\exp((m+1)/\gamma_s)\rceil$. There are at most $N^{sm}$ choices of $m$ packets from each side. Each fixed choice has the same probability $Q_m$ of meeting all cross thresholds, so

$$
Q_m\ge\tfrac12 N^{-sm}.
\tag{4}
$$

The exponent in this bound is $O_s(m^2)$, independently of $L$. Now consider $T=sLm$ independent uniform points in the original interval. Require a prescribed group of $Lm$ to fall in each $A_i$ and group them into packets. On the event in (4), every cross pair satisfies its assigned threshold. All within-side pairs have $U\ge\eta$ almost surely. Consequently

$$
a_T(U)\ge
\left(\prod_i|A_i|^{Lm}\right)\frac{N^{-sm}}2\,
\eta^{\,s\binom{Lm}{2}}\prod_{i<j}b_{ij}^{(Lm)^2}.
$$

Taking $e_T$-th roots and letting $m\to\infty$ gives a lower limit of at least

$$
\exp\!\left(-\frac{2}{s\gamma_s L^2}\right)
\eta^{1/s}\prod_{i<j} b_{ij}^{\,2/s^2}.
$$

This bound holds for the lower limit over all integer sizes. For any $t$, round up to the next multiple $T$ of $sL$. The extra factors in a clique product are at most one, hence $a_t(U)\ge a_T(U)$, and $e_T/e_t\to1$ with $s,L$ fixed. We may now let $L\to\infty$, then let the $b_{ij}$ increase to $u_{ij}$. Taking the essential supremum over tuples proves (3). Finally let $s\to\infty$ and use (2). This proves the separate one-color limit under the stated partition hypothesis.

## Passing to the two colors

Let $r=\liminf_t p_t(W)^{1/e_t}$. The partition result in the companion proof states that whenever $r<\rho<1$, there are countably many pieces covering the interval up to a null set with $1-\rho\le W\le\rho$ almost everywhere on each diagonal square. It applies to arbitrary measurable $W$. Its proof uses the Erdős–Szemerédi density theorem to find pieces on which both probabilities are bounded away from zero, then excludes large threshold cliques on these pieces to obtain the same lower bound on every square. [Proof of the partition result](GRAPHON_CLIQUE_STABILITY.md#finding-pieces-with-controlled-probabilities)

If $r<1$, choose such a $\rho$ and take $\eta=1-\rho$. Both colors satisfy the partition hypothesis. The sum of their clique densities lies between the larger density and twice that density, giving (1) and both individual limits. If $r=1$, then $p_t(W)\le1$ for $t\ge2$, so the two-color limit is one. By (2) and the same maximum bound the right-hand side of (1) must also equal one. This covers all endpoint cases without taking the logarithm of a zero edge probability.

## Sharp bounds from a single tuple size

Let $\Lambda$ be the limit in (1) and $P_s=\max\{D_s(W),D_s(1-W)\}$. Then every graphon and every $s\ge2$ satisfy

$$
\Lambda\le P_s,\qquad \Lambda^s\ge(1-\Lambda)P_s^{\,s-1}.
\tag{5}
$$

The first bound follows from (1) and monotonicity of $D_s$. For $\Lambda<1$, take in (3) the color attaining $P_s$, then let $\eta=1-\rho$ increase to $1-\Lambda$. The second inequality in (5) also holds when $\Lambda=1$.

Both bounds are sharp. Fix $P\in[1/2,1]$ and let $z=z_s(P)$ be the unique solution of $z^s=(1-z)P^{s-1}$ in $[1/2,P]$. Existence follows by testing the two endpoints, and uniqueness by strict monotonicity of $z^s/(1-z)$. Split the interval into $s$ equal parts. Set the red probability to $1-z$ within each part and $P$ across different parts. Every color probability is at most $P$, and choosing one point in each part gives $P_s=P$. For a red clique of size $t$ with part occupancies $n_i$, its conditional probability is

$$
(1-z)^{\sum_i\binom{n_i}{2}}P^{e_t-\sum_i\binom{n_i}{2}}.
$$

The maximum occurs when the occupancies differ by at most one. The internal exponent divided by $e_t$ then tends to $1/s$. One such allocation has probability at least $s^{-t}$, so the red density root tends to $(1-z)^{1/s}P^{1-1/s}=z$. All blue edge probabilities are at most $z$, and all points lie in a specified part with probability $s^{-t}$, so its root also tends to $z$. Thus equality holds in the second bound of (5) for every $s,P$. The constant graphon $W=P$ attains the first bound with $\Lambda=P_s=P$. For $s=2$ the second bound recovers the sharp inequality for the strongest edge bias.

The exact largest additive error in approximating $\Lambda$ by $P_s$ is $1-z_s(1)$. Indeed, $P=(z^s/(1-z))^{1/(s-1)}$ has derivative

$$
\frac{dP}{dz}=\frac{P}{s-1}\left(\frac{s}{z}+\frac1{1-z}\right)>1
$$

on the relevant interval, since $P\ge z$. Thus $P-z_s(P)$ increases with $P$. The example at $P=1$ attains its maximum. Writing $u=1-z_s(1)$, the equation $u=(1-u)^s\le e^{-su}$ yields $(su)e^{su}\le s$. Since $(s+1)\log(s+1)>s$ for $s\ge2$, this gives the uniform estimate

$$
0\le P_s-\Lambda\le1-z_s(1)<\frac{\log(s+1)}{s}.
$$

This uniform estimate controls the essential supremum over $s$-tuples. An averaged clique probability can be much smaller if the tuples near this supremum have tiny measure. For example, set $W=1$ within a set of measure $\delta>0$ and $W=1/2$ everywhere else. Then $\Lambda=P_s=1$ for every $s$, because $a_t(W)\ge\delta^t$. For any fixed $s$, however, $p_s(W)\to2^{1-e_s}$ as $\delta\downarrow0$. More generally, the localizing sets entering (4) can have arbitrarily small measure as the graphon varies. Ramsey extremizers change with the forbidden clique size, and the limit of $R(k,k)^{1/k}$ remains open.
