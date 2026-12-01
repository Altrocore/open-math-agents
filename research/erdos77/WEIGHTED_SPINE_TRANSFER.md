# Comparing earlier Ramsey numbers without an edge-density hypothesis

Let $M_k=R(k,k)-1$, $r=k-1$, and let $G$ be any red–blue coloring on $M_k$ vertices with no monochromatic $K_k$. We show that if $M_k^{1/k}$ has lower limit at least $3.3$ along a sequence, then, on that sequence,
$$
 \liminf M_{k-\lfloor .05k\rfloor}^{1/(k-\lfloor .05k\rfloor)}>3.2346,
 \qquad
 \liminf M_{k-\lfloor .25k\rfloor}^{1/(k-\lfloor .25k\rfloor)}>2.5292 .
$$
Both bounds come from nested induced subgraphs in each specified $G$. They apply at every red edge density. At the classical lower rate the same method gives the unconditional eventual bound
$$
                           M_k/M_{k-1}<23.4581.
$$
The earlier calculation gave $23.5$. An upper bound uniform over the steps of a sequence still allows different subsequential growth rates.

## Two distributions on maximum cliques

There are probability laws on red and blue $r$-cliques with the same distribution $\mu$ for a uniformly chosen vertex of the sampled clique. Here is a finite proof. For every partition of the host into two classes, either the first has a red $r$-clique or the second has a blue $r$-clique. Otherwise one could adjoin a new vertex with the indicated edge colors. Both colors have $r$-cliques, for example by applying this partition property with one class empty.

Take the two convex hulls of the vectors $\mathbf1_C/r$, one for each color's $r$-cliques. If the hulls were disjoint, strict separation would give real weights $w_v$ and a level $b$ with every red mean below $b$ and every blue mean above $b$, after reversing the sign if needed. The class $w_v\ge b$ then has no red $r$-clique and its complement has no blue $r$-clique, a contradiction. A point in the intersection gives the two laws. In particular $\mu(v)\le1/r$. Independently draw cliques $C,E$ from these red and blue laws. Lean verifies the common-marginal conclusion from the partition property. [Proof by finite convex separation](CommonCliqueMarginals.lean)

For a vertex $v$, let $p_v=\mu(N_R(v))$, $b_v=\mu(N_B(v))$. Their sum is $1-\mu(v)$. The expected fractions of the cliques $C,E$ which see $v$ in their respective colors are $p_v,b_v$. For $0<q<1/2$, define
$$
 V(q)=\min_{1\le j\le\lfloor r(1-q)\rfloor}
 (R(k-j,k)-1)\,\frac{\binom rj}{\binom{\lfloor r(1-q)\rfloor}j}.
                                                               \tag{1}
$$
At least $M_k-2V(q)$ vertices have both $p_v,b_v$ in $[q-1/r,1-q]$. Indeed if $p_v\ge1-q$, a uniform $j$-subset of $C$ is entirely red to $v$ with probability at least the reciprocal of the binomial ratio in (1). To see this, count the red neighbors of $v$ in $C$ and apply Jensen to the piecewise linear interpolation of $d\mapsto\binom dj$. Its forward differences are nondecreasing. Such a spine has at most $R(k-j,k)-1$ common red neighbors. Count first by vertices and then by spines. Repeat in blue. We may discard vertices where a mass equals $1-q$ as well.

This estimate accepts any upper bounds on the actual off-diagonal numbers in (1). The common-law argument is the part that uses exact extremal order.

## Keeping both clique fractions for the same targets

Write $X_v=|C\cap N_R(v)|/r$ and $Y_v=|E\cap N_B(v)|/r$. For any $[0,1]$-valued variable $X$ and $0<\epsilon<1$, the probability of $X\ge\mathbb E X-\epsilon$ is at least $\epsilon/(1+\epsilon)$, by splitting the expectation at this threshold. At each fixed $v$, the red and blue samples are independent. Hence one choice of $C,E$ has at least
$$
 (\epsilon/(1+\epsilon))^2[M_k-2V(q)]_+
$$
vertices satisfying both mass bounds and both inequalities $X_v\ge p_v-\epsilon$, $Y_v\ge b_v-\epsilon$. The same choice serves every subsequent step. [Lean check of the finite probability bound and the averaging step](PairedThinning.lean)

Starting with these vertices, choose one previously unused root from each clique at each step, retaining only vertices joined to all selected roots in the requested colors. At step $i$, put $x=i/r$. Each surviving vertex has exactly $rX_v-i$ available red neighbors in $C$ and $rY_v-i$ available blue neighbors in $E$. Double counting gives a pair of roots retaining at least the average fraction. As long as $x<q-1/r-\epsilon$, this fraction is at least
$$
 \frac{(q-1/r-\epsilon-x)(1-q-\epsilon-x)}{(1-x)^2}.              \tag{2}
$$
In fact $b_v\ge1-1/r-p_v$, and $(p_v-\epsilon-x)(1-1/r-p_v-\epsilon-x)$ is concave on $[q-1/r,1-q]$ with equal values at the endpoints. Even if the two original cliques intersect, choosing the same root in both colors retains no vertex. All retained sets after $t$ steps avoid monochromatic $K_{k-t}$, by extending a putative clique with its $t$ matching roots.

Write $h(x)=-x\log x-(1-x)\log(1-x)$ with continuous endpoint values and put
$$
 B_\theta(q)=2h(\theta)-q h(\theta/q)-(1-q)h(\theta/(1-q)).
$$
Suppose $\liminf k^{-1}\log M_k\ge a$ and $V(q)/M_k\to0$ along the indices under consideration. For each fixed $0<\theta<q$, $t=\lfloor\theta k\rfloor$, multiplying (2) and taking a Riemann sum yields
$$
 \liminf M_{k-t}^{1/(k-t)}
 \ \ge\ \exp\!\left(\frac{a-B_\theta(q)}{1-\theta}\right).         \tag{3}
$$
Indeed the limiting integrand for the log fraction at $x$ is $\log[(q-x)(1-q-x)/(1-x)^2]$, whose integral from zero to $\theta$ is $-B_\theta(q)$. One can take $\epsilon=k^{-1/4}$, so the initial fraction costs $o(k)$ in the logarithm and the factors converge uniformly on compact subintervals of $[0,q)$. This proves the simultaneous nested interpretation for every such subinterval.

For $1\le t=o(k)$ one can dispense with the initial constant fraction altogether. Independently sample uniform $t$-subsets of $C$ and of $E$. For each vertex with the mass bounds, Jensen as above gives survival probability at least
$$
 \frac{\binom{\lfloor rp_v\rfloor}t\binom{\lfloor rb_v\rfloor}t}{\binom rt^2}
 \ \ge\ \bigl(q(1-q)-O((t+1)/k)\bigr)^t .
$$
For the last bound use the smallest factor in each falling product, $p_v+b_v\ge1-1/r$, and the same endpoint minimization. The error is uniform for fixed $q>0$. Summing over at least $M_k-2V(q)$ vertices yields
$$
 \limsup (M_k/M_{k-t})^{1/t}\le 1/[q(1-q)],                       \tag{4}
$$
including bounded $t$ and $t=1$.

## A direct comparison with unequal clique thresholds

There is also a finite comparison using only the extension property and vertex degrees. For $1\le j\le r$, let $B_j(x)$ be the increasing piecewise linear interpolation of the integer values $\binom dj$ for $d\ge0$, with $\binom dj=0$ at $d<j$. Then
$$
 R(k-j,k)-1\ \ge\ M_k\,\frac{B_j\bigl(r(M_k-1)/(2M_k)\bigr)}{\binom rj}.   \tag{5}
$$
To prove this, mark every vertex by whichever of its two color degrees is larger, breaking ties arbitrarily. The partition property supplies a monochromatic $r$-clique $C$ whose vertices are all marked in its edge color. Each member of $C$ sends that color to at least $(M_k-1)/2$ vertices. Consequently a uniform host vertex has at least $r(M_k-1)/(2M_k)$ neighbors of this color in $C$ in expectation. Select a uniform $j$-subset of $C$ and count common neighbors. Jensen gives (5), since the common neighborhood avoids a $(k-j)$-clique in that color and a $k$-clique in the other. For every $j$ the same entire $C$ is available, though the selected subsets may differ.

For $1\le j=o(k)$ the right side of (5) is at least $M_k2^{-j}\exp[-O(j^2/k)]$. To check this, round the argument of $B_j$ down and write the binomial ratio as a falling product. Factor out $1/2$ at each step. At step $i<j$ the remaining factor is $1-O((i+1)/k+1/M_k)$, uniformly when $j=o(k)$. The sum of these errors is $O(j^2/k)$, since $M_k$ grows exponentially. Thus for fixed $j$ the order retained is at least $(2^{-j}-o(1))M_k$. This strengthens the elementary stopped-Pascal estimate $R(k,k)/\binom{2j}j$ used in the prescribed-count construction. For instance, putting $j=8$ there gives a single order at least $(1/256-o(1))M_k$ supporting every count from zero to $2^k$ as the exact number of monochromatic $K_k$'s in different colorings. [Prescribed-count construction](PRESCRIBED_COUNTS.md)

### Independent decrements of both thresholds

Write $N(a,b)=R(a,b)-1$, $n=N(a,b)$, $r=a-1$ and $s=b-1$, for $a,b\ge2$. Take $1\le j\le r$ and $1\le l\le s$. Set $u=(j-1)/r$, $v=(l-1)/s$. Then
$$
 u+(1-u)\left(\frac{N(a-j,b)}n\right)^{1/j}
 +v+(1-v)\left(\frac{N(a,b-l)}n\right)^{1/l}
 \ \ge\ 1-\frac1n.                                                   \tag{6}
$$
For $j=l=1$ this gives the classical Pascal inequality for $R$. To prove the general case, take a largest avoiding coloring and a number $p\in[0,1]$. Mark a vertex red if its red degree is at least $p(n-1)$ and blue otherwise. Extending by one vertex with the marked edge colors forces either a red $r$-clique of red vertices or a blue $s$-clique of blue vertices. In the red case let $D$ count the red neighbors of a uniform target in that clique. Then $\mathbb E D\ge rp(1-1/n)$. A uniform $j$-subset of the clique sees the target entirely in red with probability $\binom Dj/\binom rj$, conditional on the target. This ratio is at least $([D-j+1]_+/(r-j+1))^j$, since each factor in the falling product is at least the last when $D\ge j$. This lower bound is convex in $D$. Every such subset has at most $N(a-j,b)$ common red neighbors. Jensen gives
$$
 p(1-1/n)\le u+(1-u)(N(a-j,b)/n)^{1/j}.
$$
In the blue case the analogous bound holds for $(1-p)(1-1/n)$ and the second pair of terms in (6). For $n>1$, if (6) failed one could choose $p$ strictly between the red upper threshold and one minus the blue upper threshold, after dividing both thresholds by $1-1/n$. Both alternatives would fail. For $n=1$ the right side of (6) is zero.

At equal thresholds (5) also controls a fixed fractional decrement. For $j=\lfloor\delta k\rfloor$, $0<\delta<1/2$, Stirling's formula gives
$$
 \log (R(k-j,k)-1)\ge \log M_k-kD(\delta)-o(k),
 \qquad D(\delta)=h(\delta)-\tfrac12 h(2\delta).
$$
For example, suppose a global bound $\log R(a,b)\le Aa+Bb+O(1)$ holds with $A>\log 2$. Its diagonal consequence improves from $A+B$ to
$$
 \limsup k^{-1}\log M_k\ \le\ B+\log 2+\tfrac12\log(e^A-1).
$$
Indeed minimize $A+B-A\delta+D(\delta)$ using $D'(\delta)=\log[(1-\delta)/(1/2-\delta)]$. The minimizer is $(1/2-e^{-A})/(1-e^{-A})$. When $A\le\log 2$ the minimum occurs at zero. The improvement concerns the specified affine bound. Stronger diagonal bounds can come from other sources. A separate application of (5) rules out one numerical construction with oscillating diagonal roots. [Comparison with the oscillating table](COMPARISON_TABLE.md#an-oscillation-excluded-by-extremal-colorings)

The common marginal also supplies one family of inequalities for simultaneous decrements of both clique sizes. The same masses at each vertex witness all the inequalities at the given pair of caps. [Mixed comparisons and their limitation](FULL_BINOMIAL_COMPARISON.md)

## Numerical inputs

Lu and Wang prove $\log R(k,\ell)\le k f(\ell/k)+o(k)$ uniformly over $1\le\ell\le k$, where $f(z)=(1+z)\log(1+z)-z\log z+ze^{-z}P(z)$ and $P$ is a specified piecewise cubic. Choose $q<z<1$ and $j=\lfloor(1-z)k\rfloor$ in (1). Stirling's formula yields
$$
 \limsup k^{-1}\log V(q)\le f(z)+h(q)-z h(q/z).
$$
A strict upper bound below $a$ makes $V(q)/M_k$ exponentially small. [Lu and Wang, Section 2 and Appendix B](https://arxiv.org/html/2609.14525v1#S2)

| Lower limit of $k^{-1}\log M_k$ | $q$ | $z$ |
|---|---:|---:|
| $\log(2)/2$ | .0446203 | .04762 |
| $\log 2$ | .1202 | .1416 |
| $\log 3$ | .2711 | .3871 |
| $\log 3.3$ | .3314 | .5072 |
| 1.2472 | .3771 | .6059 |

The random-coloring lower bound supplies the first row for all sufficiently large indices in the liminf sense. Its value of $1/[q(1-q)]$ is less than $23.4581$, giving the eventual consecutive bound by (4). The other rows require the stated growth along the source subsequence. The last row needs no assumption about edge density and no CD3 bank input. Some strict lower bounds from (3) are as follows.

| Source $a$ | $\theta=.05$ | $\theta=.20$ | $\theta=.25$ | $\theta=.30$ | $\theta=.35$ | $\theta=.375$ |
|---|---:|---:|---:|---:|---:|---:|
| $\log 3.3$ | 3.2346 | 2.7996 | 2.5292 | 2.1504 | | |
| $1.2472$ | 3.4330 | 3.0727 | 2.8408 | 2.5230 | 2.0822 | 1.7669 |

The replay checks the source data by SHA-256, evaluates its cubic at the actual rational arguments, and encloses each transcendental comparison with rational arithmetic. [Numerical replay](verify_weighted_spines.py)

Run `python3 -B verify_weighted_spines.py` in this directory, or pass the pinned `source.json` as its single argument for an offline replay.

These estimates do not show that high-rate source subsequences exist. Establishing one common limiting rate for all indices and identifying that rate remain open.
