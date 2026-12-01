# A uniform random prefix at widely separated Ramsey levels

Let $W:[0,1]^2\to[0,1]$ be a symmetric measurable function. In $G(m,W)$ the $m$ latent points are independent and uniform. Conditional on the points, each pair is red independently with probability $W(x,y)$ and is blue otherwise. Write $A_t(W,b)$ for the probability that $G(\lfloor b^t\rfloor,W)$ avoids a monochromatic $K_t$. All logarithms are natural.

**Theorem.** For every fixed graphon $W$, every $b>\sqrt2$, and every $0<c<\log(b/\sqrt2)$,
$$
A_t(W,b)\le \exp[-\exp(ct)]
$$
for all sufficiently large $t$. The starting index can depend on $W$. The constant $\sqrt2$ is sharp since the fair graphon $W=1/2$ has $A_t(W,b)\to1$ for $1<b<\sqrt2$.

An earlier project note, *Monochromatic cliques in every large subset of a graphon sample* ($\mathtt{ROBUST\_GRAPHON\_SAMPLING.md}$), proves the qualitative assertion above and also permits deletion of any fixed fraction smaller than one after sampling. A companion note, *Sampling a graphon with a growing number of classes* ($\mathtt{STEP\_SAMPLING.md}$), treats finite step functions whose number of parts can vary with $t$. Here the block estimate yields a doubly exponential bound and transfers it to finite hosts at preassigned sequences of levels. For bounded graphons the final section identifies the exact exponential threshold, including its endpoint. Exceptional orderings of individual Ramsey hosts remain possible.

## A bounded region

Suppose first that some measurable $E$ of positive measure satisfies $\eta\le W\le1-\eta$ almost everywhere on $E^2$, for some $\eta>0$. Give $E$ normalized Lebesgue measure $\mu$. For either color $U=W$ or $1-W$, the clique number of the sampled color on $m$ points of $E$ is $(\kappa(U)+o_{\mathbb P}(1))\log m$, where
$$
\kappa(U)=\frac{2}{\displaystyle\inf_{\substack{g\ge0\\\int g\,d\mu=1}}
  \int g(x)g(y)\log(1/U(x,y))\,d\mu(x)d\mu(y)}.
\tag{1}
$$
The denominator lies between $\log(1/(1-\eta))$ and $\log(1/\eta)$, so taking its reciprocal preserves the stated supremum formula after reversing the optimization. This is Theorem 2.5 and formula (6) of [Doležal, Hladký and Máthé, *Cliques in dense inhomogeneous random graphs*](https://arxiv.org/pdf/1510.02335#page=4).

For $s\ge2$, sample $R(s,s)$ distinct density points of $E$ such that every off-diagonal pair is a Lebesgue point for both bounded log-color functions restricted to $E^2$ (extend by zero outside). Almost every tuple has these properties. Color each pair by a color with value at least $1/2$. Some $s$ points then have all these pair values in the same color $U$. Around each point take a disjoint interval of the same small radius intersected with $E$, and put probability $1/s$ uniformly on each of the resulting pieces. This gives an admissible density $g$. As the radius decreases, the average of $\log U$ on each cross rectangle tends to its value at the selected pair, by two-dimensional differentiation and the density-point condition. The diagonal rectangles have total probability $1/s$ and $\log U\ge\log\eta$ on them. Hence the supremum of $\int g(x)g(y)\log U(x,y)\,d\mu^2$ is at least
$$
(1-1/s)\log(1/2)+(\log\eta)/s
$$
for at least one color at each $s$. Taking $s\to\infty$ yields $\max_U\kappa(U)\ge2/\log2$.

Fix $a>\sqrt2$ and put $m=\lfloor a^t\rfloor$. With probability tending to one, at least $\lfloor |E|m/2\rfloor$ sampled points belong to $E$. The first that many points in $E$ have its normalized sampling law conditional on the membership indicators. Formula (1) implies that they span a monochromatic $K_t$ with probability tending to one, since $(2/\log2)\log a>1$.

## The complementary sparse case

Suppose no such bounded region exists for any $\eta>0$. For $0<\eta<1/2$ let $D$ indicate the pairs with $\min(W,1-W)<\eta$. For every $s$, the probability that all pairs of $s$ independent points satisfy $D=1$ is positive. Indeed, if this probability vanished at some $s\ge2$, there would be a positive-measure set on whose square $D=0$ almost everywhere. To see this, induct on $s$. At $s=2$ use the whole space. For $s>2$ and positive edge density, Fubini gives a point whose positive-measure neighborhood has zero $(s-1)$-clique density. Apply induction there. Zero edge density already gives the desired set.

Consequently we can choose $R(s,s)$ points with every pair in $D$ and with every off-diagonal pair a Lebesgue point of $W$. On some $s$ of these points the same color $U$ has values below $\eta$. Localize by equal intervals as above. On their union $B$ the mean of $U$ is at most $\eta+1/s+o(1)$, since $U\le1$ everywhere. Thus for any $d>0$ some fixed positive-measure $B$ has mean density of one color at most $d/2$.

For any $C>0$ choose $d>0$ so that every sufficiently large $m'$-vertex graph of density at most $d$ contains a clique or independent set of size at least $C\log m'$. This is a consequence of [Erdős and Szemerédi, *On a Ramsey type theorem*, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf#page=2). In the sample restricted to $B$, Markov's inequality gives probability at least $1/2$ of density at most $d$ in its sparse color. Given any $a>1$, take $C>1/\log a$ and $m'=\lfloor |B|\lfloor a^t\rfloor/2\rfloor$. The unrestricted sample contains $m'$ points in $B$ with probability tending to one. A monochromatic $K_t$ therefore occurs in the full sample with probability at least $1/3$ for all large $t$.

## Amplification and the finite-host statement

Choose $\sqrt2<a<be^{-c}$. In either case above, a block of $\lfloor a^t\rfloor$ vertices contains a monochromatic $K_t$ with probability at least $1/3$ for all large $t$. The subgraphs induced by disjoint blocks of a graphon sample are independent, including their latent points. There are $\lfloor\lfloor b^t\rfloor/\lfloor a^t\rfloor\rfloor$ full blocks. Raising $2/3$ to this power proves the theorem. For the fair graphon the expected number of monochromatic $t$-sets is $2\binom{\lfloor b^t\rfloor}{t}2^{-\binom t2}$, which tends to zero for $1<b<\sqrt2$.

Fix $b,c$ as in the theorem, any increasing integers $t_i\to\infty$, any starting index $J$, and any prescribed finite integers $L(j)\ge0$. There exist $K\ge J$ and $N$ with the following property. For **every** two-colored complete graph $H$ of order $n\ge N$, there is a $j\in[J,K]$ such that for **every** $i\in[j,j+L(j)]$,
$$
\Pr\bigl[H[S_i]\text{ avoids a monochromatic }K_{t_i}\bigr]
\le \exp[-\exp(c t_i)],
\qquad |S_i|=\lfloor b^{t_i}\rfloor .
\tag{2}
$$
Here $S_i$ is a uniform subset and may be taken as a prefix of one uniform random ordering. The starting block $j$ may depend on the host.

For fixed $t$, $A_t(W,b)$ is continuous in cut distance. It is a finite sum of induced densities, each a finite linear combination of ordinary subgraph densities. Choose $c<c'<\log(b/\sqrt2)$. The open sets defined by the inequalities $A_{t_i}(W,b)<\frac12\exp[-\exp(ct_i)]$ throughout each finite block $[j,j+L(j)]$, $j\ge J$, cover graphon space by the theorem at $c'$. A finite subcover exists by cut-metric compactness. Let $K$ be the largest selected $j$. For the step graphon of $H$, sampling gives a uniform ordered sample with replacement. Conditional on no repeated vertex, this is the uniform ordering law on the given sample size. The collision probability is at most $\binom{\lfloor b^{t_i}\rfloor}{2}/n$. Choose $N$ so this is at most $1/2$ simultaneously on all finitely many selected blocks. Conditioning then costs at most a factor two and proves (2). [Borgs, Chayes, Lovász, Sós and Vesztergombi, *Convergent sequences of dense graphs I*, Proposition 3.6 and Theorem 3.7](https://arxiv.org/pdf/math/0702004#page=18)

Increasing $N$ can put those finitely many $t_i$ arbitrarily far below a specified growing host threshold. Formula (2) bounds the fraction of successful orderings there. The resulting $K$ depends on $J$ and on the prescribed levels. The [365-fold extraction proof](cd3/WINDOW365.md) controls a different range, in which the tested clique sizes are proportional to the host threshold.

The earlier resilience theorem also gives (2) for the event that an avoiding subset of size at least $\delta |S_i|$ exists inside the prefix, for any fixed $\delta>0$ up to one. Indeed, call a full block of $\lfloor a^t\rfloor$ vertices bad if it has an avoiding subset of relative size at least $\delta/2$. The block failure probabilities tend to zero and the blocks are independent. Once the discarded remainder has size $o(\lfloor b^t\rfloor)$, a global avoiding set of relative size $\delta$ requires at least a $\delta/3$ fraction of bad full blocks. For $B$ full blocks and individual failure probability $p_t$, this has probability at most $2^B p_t^{\delta B/3}\le e^{-B}$ eventually. The strengthened event is again a property of a fixed finite induced graph at each $t$, so the same compact-cover proof applies.

## Exact threshold when both colors are bounded away from zero

Suppose $\eta\le W\le1-\eta$ almost everywhere on the whole space. Write $H_U=\sup_g\int g(x)g(y)\log U(x,y)\,dxdy$ over probability densities $g$, and
$$
D_s(U)=\mathop{\rm ess\,sup}_{x_1,\ldots,x_s}
\exp\!\left(\binom{s}{2}^{-1}\sum_{i<j}\log U(x_i,x_j)\right).
$$
For every $s$, sampling $s$ points independently with density $g$ gives $H_U\le\log D_s(U)$ by taking expectations. Conversely choose a tuple of Lebesgue points of the pair functions with the average log within $\epsilon$ of $\log D_s(U)$, and localize it as in the bounded-region proof. This gives
$$
H_U\ge(1-1/s)(\log D_s(U)-\epsilon)+(\log\eta)/s.
$$
Letting $\epsilon\downarrow0$ and $s\to\infty$ proves $\lim_s\log D_s(U)=H_U$. Put $D=\max_U e^{H_U}$. Then $\max_U\kappa(U)=2/(-\log D)$ by (1), so $A_t(W,b)\to0$ for $b>D^{-1/2}$. The same $D$ is the limiting root of the sum of the two clique densities. [Clique-density limit](GRAPHON_CLIQUE_LIMIT.md)

At and below the threshold, $A_t(W,b)\to1$ for $1<b\le D^{-1/2}$. Indeed, the finite inequality at $s=t$ gives $(t-1)\log D_t(U)\le t H_U-\log\eta$. The probability that $t$ specified vertices span a clique in $U$ is at most
$$
D_t(U)^{\binom t2}\le e^{t^2 H_U/2}\eta^{-t/2}.
$$
Hence the expected total number of monochromatic $K_t$ among $m$ sampled vertices is at most $2(mD^{t/2}/\sqrt\eta)^t/t!$. Even at $m=\lfloor(\sqrt\eta/e)tD^{-t/2}\rfloor$, this tends to zero by Stirling's formula.

The avoidance direction has a separate extension to general $W$. Let $\Lambda$ be its limiting monochromatic clique-density root and suppose $\Lambda<1$. For both colors the finite tuple bound $D_t(U)^{t-1}\le\Lambda^t/(1-\Lambda)$ holds by inequality (5) of the [clique-density limit proof](GRAPHON_CLIQUE_LIMIT.md#sharp-bounds-from-a-single-tuple-size). Substitution in the same first moment proves avoidance with high probability at $m=\lfloor(\sqrt{1-\Lambda}/e)t\Lambda^{-t/2}\rfloor$. The packet construction in the companion proof supplies the matching occurrence direction for arbitrary graphons. It also gives the almost-sure growth rate of the two-color maximum. [Exact sampling rate](FIXED_GRAPHON_RAMSEY_RATE.md)
