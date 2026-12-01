# What a single edge flip forces above Spencer's coefficient

Fix $\alpha>0$, let $n=\lfloor\alpha k2^{k/2}\rfloor$, and color each pair of vertices independently red or blue with equal probability. Write $\alpha_0=\sqrt{2}/e$ and $r=\alpha/\alpha_0$. Spencer's lower bound for $R(k,k)$ has leading coefficient $\alpha_0$ on this scale. We ask what happens if we try to repair a typical coloring at a larger coefficient. [Spencer, *Ramsey's theorem—a new lower bound*](https://doi.org/10.1016/0097-3165(75)90071-0)

For a pair $e=xy$ and a color $c$, call a $(k-2)$-set $U$ disjoint from $e$ a **petal** if every edge of $\{x,y\}\cup U$ other than $xy$ has color $c$. This definition leaves the color of $xy$ free. Let $P(e,c)$ be the maximum number of pairwise disjoint such sets $U$.

**Theorem.** Suppose $r>1$ and put $\gamma=\min\{\log_2 r,1/2\}$. For every fixed $\epsilon>0$, with probability tending to one,

$$
2^{(\gamma-\epsilon)k}\ \le\ P(e,c)\ \le\ 2^{(\gamma+\epsilon)k}
\qquad\text{for every pair }e\text{ and both colors }c.
$$

Consequently, in every recoloring of the sampled graph that avoids monochromatic $K_k$, each edge flipped to blue requires at least $2^{(\gamma-\epsilon)k}$ distinct original blue edges to flip to red. Each edge flipped to red has the corresponding requirement with the colors interchanged. Indeed, each petal in its new color requires an opposite flip on its supporting edges. Disjoint petals share only the original pair, which is excluded from those supports. Two different flipped roots may use the same compensating edge.

## Rooted overlap estimate

Let $h=k-2$, $b=\binom{k}{2}$ and $X$ count all petals in a fixed color at a fixed pair. If we exclude a predetermined set of vertices outside the pair, let $m$ denote the number of remaining candidate vertices. Each petal requires $b-1$ independent edge colors, so $\lambda_m=\mathbb E X=\binom{m}{h}2^{-(b-1)}$. Without exclusions, Stirling's formula gives

$$
\lambda:=\lambda_{n-2}=(1+o(1))\frac{2}{\alpha^2\sqrt{2\pi k}}\,r^k.
\tag{1}
$$

For $m=n-2-o(n/k)$ we have $\lambda_m=(1+o(1))\lambda$. Two proposed petals with $j$ common vertices share $\binom j2+2j$ required edge colors. This is why even a single shared outside vertex counts in the rooted calculation. Including the diagonal term, the normalized sum of the joint probabilities of dependent ordered pairs is

$$
D_m=\sum_{j=1}^{h}
\frac{\binom hj\binom{m-h}{h-j}}{\binom mh}\,2^{\binom j2+2j}
=O(h^3/m)+(1+o(1))/\lambda_m.
\tag{2}
$$

For $1\le j\le h/2$ the summand is at most $(4h^2/m)^j2^{\binom j2}$. Indeed a specified $j$-subset of the first petal lies in the second with probability $(h)_j/(m)_j\le(h/m)^j$, where $(v)_j$ denotes a falling factorial. This upper bound is log-convex in $j$. Its first value is $4h^2/m$, and its value at $\lfloor h/2\rfloor$ is $2^{-\Omega(h^2)}$ since $\log_2 m=h/2+O(\log h)$. Summing gives $O(h^3/m)$. For $j=h-i>h/2$ the summand is exactly

$$
\lambda_m^{-1}\binom hi\binom{m-h}i\,
2^{-i(h+2)+i(i+1)/2}.
$$

The $i=0$ term is $\lambda_m^{-1}$. For $1\le i<h/2$ the remaining terms are bounded by $\lambda_m^{-1}[hm\,2^{-h-2+(i+1)/2}]^i$, with bracket at most $2^{-h/4+O(\log h)}$. This proves (2) uniformly in the indicated range of $m$.

Janson's inequality gives $\Pr(X=0)\le\exp[-1/(2D_m)]$ with this diagonal-inclusive convention. Also $\operatorname{Var}(X)/\lambda_m^2\le D_m$, because disjoint edge supports are independent. Rooted counts and truncation also appear in earlier work on the independence number of a random graph. [Janson, Łuczak and Ruciński, *An exponential bound for the probability of nonexistence of a specified subgraph in a random graph*, paper 72](https://www2.math.uu.se/~svantejs/papers/) · [Krivelevich, Sudakov, Vu and Wormald, Lemma 2.2](https://users.monash.edu.au/~nwormald/papers/indept.pdf)

## Uniform packing and its converse

Fix $0<\eta<\gamma$, put $t=\lceil2^{\eta k}\rceil$, and allow any excluded set of at most $ht$ outside vertices. This leaves $m=n-2-o(n/k)$, so (1) and (2) bound the failure probability for each fixed pair, color and excluded set by $\exp[-2^{(\gamma-o(1))k}]$. There are at most $2\binom n2(ht+1)n^{ht}$ choices. The logarithm of this number is $2^{(\eta+o(1))k}$. With probability tending to one every choice leaves a petal. Greedily exclude each petal after selecting it to obtain $t$ disjoint petals at every pair in both colors.

Conversely, the edge supports of $t$ disjoint petals at a fixed root are independent because they omit the root edge. The expected number of unordered families of $t$ disjoint petals is at most $\lambda^t/t!$. Thus

$$
\Pr\big[\max_{e,c}P(e,c)\ge t\big]
\le 2\binom n2(e\lambda/t)^t.
\tag{3}
$$

For $t=\lceil2^{\eta k}\rceil$ with $\eta>\log_2r$, this tends to zero. Every packing also has at most $(n-2)/h$ petals. Together these bounds prove the theorem for both extrema over all pairs and colors.

When $r<1$, the sharper bound $2\binom n2\lambda^t/t!$ tends to zero for any fixed integer $t>1/\log_2(1/r)$. When $r=1$, (1) and (3) give $\max_{e,c}P(e,c)=O(k/\ln k)$ with probability tending to one. For instance $t=\lceil k/\ln k\rceil$ suffices. In both cases a fixed pair and color have no petal with probability tending to one, and the fraction of pairs having any petal in either color tends to zero in probability by (1) and Markov's inequality. The endpoint calculation uses the specified $n=\lfloor\alpha_0 k2^{k/2}\rfloor$.

## How many disjoint petals can be retained?

The following estimates hold simultaneously for every pair and both colors with probability tending to one. Recall that $\lambda$ is the expected **total** number of petals at one pair in a specified color.

| Coefficient range | Size of a largest disjoint packing |
| --- | --- |
| $1<r<\sqrt2$ | $P(e,c)=(1+o(1))\lambda$ |
| $r=\sqrt2$ | $(1-o(1))n/(4h^2)\le P(e,c)\le (1+o(1))\lambda$ |
| $r>\sqrt2$ | $(1-\sqrt2/r-o(1))n/(4h)\le P(e,c)\le (1+o(1))n/(4h)$ |

**Concentration of the packing.** Order the $n-2$ vertices outside a fixed pair. Expose, as one independent trial per vertex, its two edges to the pair and its edges to earlier outside vertices. A packing of $v$ petals is certified by the $hv$ trials belonging to its vertices. If a second outcome has packing number at most $u<v$, at least $v-u$ of these trials must differ. Otherwise more than $u$ of the certified disjoint petals survive unchanged. In Talagrand's convex distance, give these $hv$ coordinates weight $1/\sqrt{hv}$ each and all other coordinates weight zero. His product-space inequality yields, for integers $0\le u<v$,

$$
\Pr(P\le u)\Pr(P\ge v)\le\exp\!\left(-\frac{(v-u)^2}{4hv}\right).
\tag{5}
$$

This certificate uses vertex trials even though individual edge colors were independent in the original model. [Talagrand, *Concentration of Measure and Isoperimetric Inequalities in Product Spaces*, Theorem 4.1.1](https://arxiv.org/pdf/math/9406212#page=50)

Let $Y$ count ordered pairs of distinct intersecting petals at this root. Separating $j=1$ in (2) with $m=n-2$ gives

$$
\frac{\mathbb E Y}{\lambda^2}
=(1+o(1))\frac{4h^2}{n}+O\!\left(\frac{2^{-\Omega(k)}}{\lambda}\right).
\tag{6}
$$

Indeed the probability of exactly one common vertex is $(1+o(1))h^2/n$, and its joint probability factor is 4. The range $2\le j\le h/2$ contributes $O(h^5/n^2)$ by log-convexity, and the previously estimated large-overlap terms omit $i=0$. When $1<r<\sqrt2$, (6) gives $\mathbb E Y/\lambda=2^{-\Omega_\alpha(k)}$. Discarding all petals involved in an intersection loses at most $Y$, so $X-Y\le P\le X$. By (2), Chebyshev's inequality and Markov's inequality, $|P-\lambda|\le\lambda/k$ with probability tending to one at a fixed pair. Use (5) twice, taking an inner endpoint at $\lambda(1\pm1/k)$ and an outer endpoint at $\lambda(1\pm2/k)$, with integer rounding. The two outer tails are each at most $2\exp[-\Omega(\lambda/k^3)]$, which can be summed over all roots and colors.

When $r=\sqrt2$, $\lambda h^2/n$ grows on the order of $\sqrt{k}$. The graph on the $X$ petals joining intersecting pairs has $Y/2$ edges. Its independence number is at least $X^2/(X+Y)$ by the independence-number bound in terms of average degree. Markov gives $Y\le(1+1/k)\mathbb E Y$ with probability at least $1/(k+1)$, and (2) gives $X=(1\pm1/k)\lambda$ with failure probability $o(1/k)$. By (6), both conditions together imply $P\ge v_k$ for a deterministic $v_k=(1-o(1))n/(4h^2)$ with probability at least $1/(2k)$. Apply (5) to $v=\lfloor v_k\rfloor$ and $u=\lfloor(1-1/k)v\rfloor$. The probability of the lower tail is at most $2k\exp[-\Omega(v/k^3)]$. For the upper tail, $P\le X$ gives the inner endpoint at $(1+1/k)\lambda$ as before. Both estimates are uniform after taking a union bound.

**Positive fraction of the common neighborhood.** Suppose $r>\sqrt2$. For each pair and color, its common neighborhood has binomial order $N$ with parameters $n-2$ and $1/4$. Chernoff's inequality and a union bound put every such $N$ within a factor $1\pm k^{-2}$ of $(n-2)/4$ with probability tending to one. For a fixed root and color, condition just on its incident edges. Edges inside its common neighborhood are still independent and fair.

Put $\theta=\sqrt2/r+k^{-1/2}$ and $m_0=\lceil\theta N\rceil$. In a specified $m_0$-subset of the neighborhood the expected number of $h$-cliques of the chosen color is

$$
\mu=\binom{m_0}h2^{-\binom h2}=(1+o(1))\theta^h\lambda.
$$

This uses $2h+\binom h2=b-1$. By (1), $\mu/n\to\infty$ since $(r\theta/\sqrt2)^k$ grows as $\exp(\Omega_\alpha(\sqrt{k}))$. In the ordinary clique Janson sum, the first dependent overlap is $j=2$ and the shared-edge exponent is $\binom j2$. Log-convexity for $2\le j\le h/2$ now gives $O(h^5/m_0^2)$. For $j=h-i>h/2$ the summand is bounded by $\mu^{-1}[hm_0\,2^{-h+(i+1)/2}]^i$, giving $(1+o(1))/\mu$ in total. The probability of no $h$-clique is therefore at most $\exp[-\Omega(\min\{\mu,m_0^2/h^5\})]=\exp[-\omega(n)]$. This absorbs all $2^N$ subsets, then all pairs and colors. Greedily pack while at least $m_0$ vertices remain. The packing covers at least $N-m_0$ vertices, giving the stated lower bound. The upper bound follows because each petal uses $h$ vertices of the common neighborhood.

## A bound on opposite flips across the whole graph

Assume $r>1$. Write $M=\binom n2$ and let $T_c$ count original monochromatic $K_k$ in color $c$. With probability tending to one, every successful recoloring has the following properties, simultaneously for both choices of $c$.

* At least $(1-o(1))M/(2b)$ original edges of color $c$ change color.
* At least $(1-o(1))T_c$ distinct $k$-sets initially have a unique edge of color $c$ and undergo both a flip of that edge and a flip of an original opposite-color edge.

To prove this, write $X_e^c$ for the unconditioned number of petals of color $c$ at $e$. Equations (1) and (2) give $\operatorname{Var}(X_e^c)/\lambda^2\le 2^{-\Omega_\alpha(k)}$. By Cauchy–Schwarz in expectation followed by Markov's inequality, with probability tending to one,

$$
\sum_{e,c}|X_e^c-\lambda|=o(M\lambda/b).
\tag{4}
$$

The original number of edges of either color is $(1/2+o(1))M$. Since $bT_c=\sum_{e\text{ originally }c}X_e^c$, (4) implies $T_c=(1+o(1))M\lambda/(2b)$. Let $F_c$ consist of the original edges of color $c$ that change in a successful recoloring. Each original monochromatic clique of color $c$ meets $F_c$. Hence

$$
T_c\le\sum_{e\in F_c}X_e^c\le\lambda|F_c|+o(T_c).
$$

This proves the first claim. Writing $\bar c$ for the opposite color, (4) also gives $\sum_{e\in F_c}X_e^{\bar c}\ge T_c-o(T_c)$. This sum counts distinct $k$-sets because $e$ is their unique original edge of color $c$. After that edge flips, at least one of the remaining edges must flip to prevent a monochromatic clique in color $\bar c$. This proves the second claim, with no independence assumption on how the repair was chosen.

The preceding estimates concern both flip directions in the same fair coloring at a fixed classical coefficient. Earlier repair estimates in this project bound the cost or information required for one-color clique deletion. The present argument gives a necessary condition for successful simultaneous recoloring. It yields no improved Ramsey lower bound. [One-color edit masks](REPAIR_INFORMATION.md) · [One-color deletion and avoidance entropy](AVOIDANCE_ENTROPY.md)
