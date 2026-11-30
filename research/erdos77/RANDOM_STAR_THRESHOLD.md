# The threshold for adding a vertex to a random coloring

Call a proposed new vertex *admissible* if it creates no new red clique of order $s+1$ and no new blue clique of order $t+1$. Equivalently, its red neighbors contain no red $K_s$, and its blue neighbors contain no blue $K_t$. Old forbidden cliques may be present. Failure for every proposed vertex is vertex semisaturation in this asymmetric setting. [Definition and related saturation results](https://arxiv.org/abs/2004.06097)

Give all old edges independent colors with red probability $p$. Suppose $s,t$ tend to infinity, $p$ stays in a compact subinterval of $(0,1)$, and the two positive scales
$$
 A=(s/\mathrm e)p^{-s/2},\qquad B=(t/\mathrm e)(1-p)^{-t/2}
$$
have a ratio bounded above and below away from zero. In particular $s$ and $t$ are comparable. Put $S=A+B$ and $\theta=A/S$. For each fixed $0<\epsilon<1$, with probability tending to one the following statements hold in their respective regimes.

* At $n=\lfloor(1-\epsilon)S\rfloor$, an independently proposed star with red bias $\theta$ has conditional probability at least $\exp[-o(n)]$ of being admissible. There are at least $\exp[(h(\theta)-o(1))n]$ admissible stars, where $h$ is binary entropy in natural logarithms.
* At $n\ge\lceil(1+\epsilon)S\rceil$ there is no admissible star. More quantitatively, whenever $\ln n=O(\min(s,t))$ and $n\ge(1-o(1))S$, the **largest induced subset admitting a star** has order $(1+o(1))S$. Thus at $n\ge(1+\epsilon)S$ a fraction bounded away from zero of the vertices must be discarded. If $n/S\to\infty$, almost all vertices must be discarded.

For $p=1/2$ and $s=t=k$, the threshold for semisaturation is $(2/\mathrm e) k2^{k/2}$. This has the same leading constant as Spencer's local-lemma lower bound for $R(k+1,k+1)$. In every actual $(k+1)$-avoider, deleting a vertex leaves a subgraph to which its old star is admissible. In a largest avoider, the minimum deletion count is exactly one. Thus at any index where its order exceeds $(1+\epsilon)(2/\mathrm e) k2^{k/2}$, the largest avoider and a typical fair coloring of the same order differ on this statistic by a linear number of vertices. The random result alone places no upper bound on the order of an actual avoider. [Spencer, *Ramsey’s theorem — a new lower bound*](https://www.sciencedirect.com/science/article/pii/0097316575900710)

## A uniform estimate on the number of rooted cliques

Use $u=s$ and $q=p$ for red, or $u=t$ and $q=1-p$ for blue. In this section $m=\Theta(u q^{-u/2})$ and the constants in these bounds and the bounds on $q$ are fixed. Write $L=\ln(1/q)$, $\nu=\binom mu q^{\binom u2}$ and $\mu=(u/m)\nu$. Both $|\ln\mu|$ and $|\ln\nu|$ are $O(u)$ by Stirling's formula. For every fixed $b>0$, with probability tending to one every vertex is in at most $e^{bu}\max(1,\mu)$ cliques of order $u$ in the color under consideration.

To prove this, condition on a fixed $u$-set $C$ being a clique. The expected number of other cliques meeting it in exactly $r=u-d$ points is at most
$$
 \binom ur\frac{(C_0 u)^d}{d!}\,q^{d(r-1)/2}
$$
for a fixed constant $C_0$. Indeed the $d$ exterior points require $rd+\binom d2$ independent edges and $m\le C_0u q^{-u/2}$. The first two factors are at most $e^{O(u)}$ uniformly in $d$. After multiplication by $\nu$, the same exponential bound holds with a possibly larger $O(u)$. Choose a large fixed $J$. Summing shows that with high probability no two cliques share $r$ points for $J\le r\le u-J$, since the smallest $d(r-1)$ on this interval is at least $(J-1)(u-J)$.

Given $C$, an outside vertex sees at least $u-J$ of its members in the required color with probability at most $u^{O(J)}q^{u-J}$. The expected number of choices of $C$ and $J'$ distinct such vertices is at most $\nu[m u^{O(J)}q^{u-J}]^{J'}=o(1)$ for sufficiently large fixed $J'$. Hence every clique has at most $u^{O(J)}$ cliques that differ from it on at most $J$ vertices. On these two high-probability events, greedy selection from any family of cliques through a fixed root produces a subfamily with pairwise overlaps below $J$, losing at most a polynomial factor in $u$.

Fix an integer $a$. The expected number of ordered $a$-tuples of such low-overlap cliques through a fixed vertex is at most $(1+o(1))\mu^a$. Conditional on any preceding tuple being present, a new candidate meets its union in the root and at most $aJ$ other vertices. For $i$ additional shared vertices the conditional probability multiplier is at most $q^{-\binom{i+1}{2}}$, while the fraction of rooted candidates containing $i$ specified union points, summed over choices, is at most $(O(a u^2)/m)^i$. For $1\le i\le aJ$ the sum is $o(1)$. With only the root shared the probability is unchanged. Iteration proves the moment estimate. A family with $T$ pairwise low-overlap members produces $(T)_a$ ordered tuples. Use Markov's inequality and take $a$ large enough that $m e^{-abu/2}\to0$. Allowing for the polynomial loss proves the uniform bound.

## Admissible assignments below the threshold

At $n=(1-\epsilon)S+O(1)$ draw all proposed star colors independently with red probability $\theta$. A red $s$-clique gives a bad event of probability $\theta^s$. For its rooted mean,
$$
 \mu_R\theta^s\le e^{-c s}
$$
for some $c>0$ and all large $s$, by substituting $n\theta\le(1-\epsilon)A+O(1)$ in the formula for $\mu$. The same holds for blue with $1-\theta$. Both biases stay away from one. The uniform rooted estimate, with a sufficiently small $b$, implies that at every vertex the sum of probabilities of bad events using that vertex is at most $e^{-c'\min(s,t)}$. This statement concerns the random old coloring.

Now fix such an old coloring. Events on disjoint vertex sets are independent. For each event $E$ use the local lemma parameter $2\Pr(E)$. The sum of the parameters of events sharing a vertex with $E$ is $o(1)$, even after summing over its $O(s+t)$ vertices. Their product of $1-2\Pr(E')$ is therefore at least $1/2$. The asymmetric local lemma gives an avoidance probability at least $\prod_E(1-2\Pr(E))\ge\exp[-o(n)]$, since the sum of event probabilities is $o(n)$. For each fixed tolerance, the complement of the typical set of bias-$\theta$ stars has exponentially small probability by a binomial tail bound. On the typical set a single star has probability at most $\exp[-(h(\theta)-o(1))n]$ as the tolerance decreases. This proves the count.

## The largest subset on which an apex is possible

For one color, a fixed set of $m=\lceil(1+\epsilon)A\rceil$ vertices has expected red $K_s$ count $\nu\ge A e^{c s}$ for some $c>0$. For two uniform $s$-sets in it put
$$
 T_i=\frac{\binom si\binom{m-s}{s-i}}{\binom ms}\,p^{-\binom i2}.
$$
The normalized Janson dependency sum including the diagonal is at most $\sum_{i=2}^s T_i=O(s^4/m^2+1/\nu)$. Indeed the ratios of consecutive terms are $p^{-i}(s-i)^2/[(i+1)(m-2s+i+1)]$. Up to $s/4$ these are $o(1)$, and from $3s/4$ to $s-1$ they diverge uniformly. The terms between those ranges are $\exp[-\Omega(s^2)]$ by the estimate $(O(s^2)/m)^i p^{-\binom i2}$. Finally $T_s=1/\nu$. Janson’s inequality bounds the no-clique probability by $\exp[-\Omega(\min(m^2/s^4,\nu))]$. This exponent dominates $m\ln n$ when $\ln n=O(s)$. Union over all $m$-subsets gives an upper bound $(1+o(1))A$ on any red-clique-free subset, using arbitrary fixed $\epsilon$. Interchanging colors gives $(1+o(1))B$ on the blue side. A partially admissible star uses at most the sum. For the full-star upper statement with unrestricted $n$, first restrict to $\lceil(1+\epsilon)S\rceil$ old vertices. [Janson's inequality and related lower-tail bounds](https://arxiv.org/abs/1406.1248)

For the matching lower bound choose disjoint prescribed subsets of sizes $\lfloor(1-\epsilon)A\rfloor$ and $\lfloor(1-\epsilon)B\rfloor$. The expected numbers of forbidden cliques on their respective sides are $o(S)$ by Stirling's formula. With high probability deleting one vertex per surviving forbidden clique costs $o(S)$. The remainder admits the prescribed red and blue star. Let $\epsilon$ decrease to obtain the result.

## A narrower window in the fair case

Put $A=(k/\mathrm e)2^{k/2}$ and $n=\lfloor 2A\exp(c\ln k/k)\rfloor$. For fixed $c<-1/2$ an admissible star exists with high probability. For fixed $c>3/2$ no star exists with high probability.

For the lower claim, all red and blue vertex degrees are $n(1+O(k^{-2}))/2$ with high probability by Chernoff's bound and a union bound. Conditional only on one vertex's neighborhood, its rooted clique count is an ordinary $(k-1)$-clique count on that neighborhood. The mean is $(1+o(1))\mu$, where $\mu=\binom{n-1}{k-1}2^{-\binom k2}$ and $2^{-k}\mu=\Theta(k^{c-1/2})$. The unrooted overlap estimate in the preceding paragraph gives relative variance $O(k^4/n^2+1/\mu)$ uniformly over these neighborhood sizes. Chebyshev and a union bound over vertices and colors give rooted counts at most $2\mu$ with high probability since $n/\mu=o(1)$. Each star event then has at most $4k\mu$ neighbors, and $k\mu 2^{-k}=o(1)$ for $c<-1/2$. The local lemma applies. For the upper claim use Janson on every half-set. The mean there is $\Theta(n k^{c-3/2})$, and the dependency estimate gives a lower-tail exponent $\omega(n)$ when $c>3/2$. Union over at most $2^n$ sets and both colors proves the claim.
