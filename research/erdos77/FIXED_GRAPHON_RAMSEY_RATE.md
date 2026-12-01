# The monochromatic clique growth rate of every fixed graphon

Fix a symmetric measurable function $W:[0,1]^2\to[0,1]$. Sample an infinite sequence of independent uniform labels. Conditional on the labels, draw each edge independently with red probability $W(x,y)$ and blue probability $1-W(x,y)$. Let $H_n$ be the largest monochromatic clique on the first $n$ vertices. All logarithms are natural.

For a color $U\in\{W,1-W\}$ and $s\ge2$ define
$$
D_s(U)=\mathop{\rm ess\,sup}_{x_1,\ldots,x_s}
\left(\prod_{i<j}U(x_i,x_j)\right)^{1/\binom s2},
\qquad \Lambda=\max_U\inf_{s\ge2}D_s(U).
$$
The geometric average of the normalized products on the $s$-subtuples of any $(s+1)$-tuple equals its own normalized product. Consequently $D_s(U)$ decreases with $s$. Finite Ramsey applied to the color of probability at least $1/2$ gives $\Lambda\ge1/2$: for each $s$ at least one color has $D_s(U)\ge1/2$, and there are only two colors.

**Theorem.** For every fixed $W$, almost surely
$$
 \lim_{n\to\infty}\frac{H_n}{\log n}
   = \frac{2}{\log(1/\Lambda)},
$$
with value $+\infty$ when $\Lambda=1$. Equivalently, for $n=\lfloor b^t\rfloor$ and fixed $b>1$, a monochromatic $K_t$ occurs with probability tending to one if $b>\Lambda^{-1/2}$. If $b\le\Lambda^{-1/2}$ its probability tends to zero. On the occurrence side the avoidance probability is at most $\exp(-\exp(ct))$ eventually for every $0<c<\log(b\sqrt\Lambda)$.

For example, the fair constant graphon gives $\Lambda=1/2$ and $H_n/\log_2 n\to2$. For any graphon with values only zero and one, $\Lambda=1$ by finite Ramsey, since for every $s$ one of the colors has positive $s$-clique density. This implies $H_n/\log n\to\infty$ even though the clique number in one specified color can oscillate. Doležal, Hladký and Máthé give the one-color oscillation example and the variational law under a positive lower bound on the edge probabilities. The argument below allows zero probabilities between parts. It concerns a single fixed sampling rule. The Ramsey number maximizes over colorings that can change with $t$. [Doležal, Hladký and Máthé, Proposition 2.1 and Theorem 2.5](https://arxiv.org/html/1510.02335)

## A partition with positive probabilities inside each part

Suppose $\Lambda<1$ and choose $\Lambda<\rho<1$. For some $s$ both colors satisfy $D_s(U)<\rho$. Each indicator $\mathbf1_{\{U>\rho\}}$ has zero $s$-clique density. Their union has zero $R(s,s)$-clique density by finite Ramsey. A zero-one graphon with zero $k$-clique density has a positive-measure independent set inside every positive-measure restriction. For $k=2$ this follows from zero edge density. For $k>2$ and positive edge density, choose a point with a positive-measure neighborhood on which the $(k-1)$-clique density vanishes, using Fubini, then use induction. Iteratively take an independent part of measure at least half the supremum available in the remainder. A positive-measure final remainder would contain an independent set of fixed positive measure available at every step. This gives a countable partition up to a null set. On each part's square both color probabilities are at least $\eta=1-\rho$. This elementary partition argument also appears in the published graphon literature. [Doležal, Hladký and Máthé, Theorem 2.3](https://arxiv.org/html/1510.02335)

## Finding a finite pattern of pair probabilities

Fix $b>\Lambda^{-1/2}$ and a color $U$ attaining $\Lambda$. For now assume $\Lambda<1$. Choose $s$ large. Because $D_s(U)\ge\Lambda$, there is a tuple with positive off-diagonal values whose mean log edge probability is arbitrarily close to or greater than $\log\Lambda$. Take its points distinct, each a density point of its partition part and each off-diagonal pair a Lebesgue point of $U$. These conditions hold almost surely and the near-optimal tuples have positive measure. Choose positive numbers $p_{ij}=p_{ji}<U(x_i,x_j)$ sufficiently close to these off-diagonal values. Set $p_{ii}=\eta$ and $M_{ij}=-\log p_{ij}$. With $s$ large enough and the approximation accurate enough the uniform probability vector has quadratic cost less than $2\log b$, since the diagonal accounts for only $1/s$ of its mass.

Minimize $x^\top Mx$ on the probability simplex and call the minimum $C$. Write $x$ for a minimizer. On its support $(Mx)_i=C$. Indeed, transferring an infinitesimal mass in either direction between two positive coordinates shows equality of those coordinates of $Mx$, and their weighted sum is $C$. Discard the zero coordinates. Choose integer quotas $k_i$ supported there with $\sum k_i=t$ and $|k_i-tx_i|\le1$. For every vector of overlap counts $0\le d_i\le k_i$ summing to $j$, entrywise nonnegativity gives
$$
 d^\top M d\le d^\top M k\le j(tC+O(1)).
 \tag{1}
$$
All constants depending on the chosen finite matrix are independent of $t$.

## Sampling sets with controlled overlaps

Let $a=\log b$ and choose $0<\xi<a-C/2$. Around each retained point choose a small interval intersected with its partition part, giving disjoint positive-measure cells $A_i$. On each $A_i^2$, $U\ge p_{ii}$ almost everywhere. For every $i\ne j$, the fraction of pairs in $A_i\times A_j$ with $U<p_{ij}$ can be made smaller than any prescribed positive $\delta$ by differentiation. The almost-everywhere bounds within cells hold simultaneously on the finitely many sampled within-cell pairs with probability one. Below we choose $\delta$ before fixing these cells. A set is admissible when it has the prescribed quotas and all its cross pairs satisfy their lower bounds.

Write $s'$ for the number of retained cells. With probability tending to one, each full cell in the sample has $N_i\ge c_0 n$ vertices for a fixed $c_0>0$. Conditional on their memberships the labels in the cells are independent with the normalized cell laws. In each cell choose a uniform subpool of $\ell=\lfloor e^{\xi t}\rfloor$ vertices without replacement, independently between cells. We claim that, jointly over labels and subpools, an admissible set exists inside their union with probability tending to one. For $s'=1$ this holds immediately. For $s'\ge2$ use the following argument.

Order each subpool uniformly and split it into $P=\lfloor\ell/L\rfloor$ disjoint groups of $L$ vertices, with $L$ a fixed integer to be chosen. Join two groups on different sides if every cross pair of their labels meets its bound. The probability a fixed transversal of $s'$ groups forms a clique is at least $1-\binom{s'}2 L^2\delta$. Choose $\delta$ small enough to make this at least $3/4$. Given memberships, the selected subpool labels have independent cell laws. Two transversals sharing no group are independent. The variance of the fraction of transversal cliques is at most $s'/P$ by counting the pairs of transversals that share a group. Thus with probability tending to one this graph has at least $P^{s'}/2$ cliques of order $s'$.

Nikiforov's theorem gives a complete $s'$-partite subgraph with at least $\gamma_{s'}\log P$ groups per side for all sufficiently large $P$, where $\gamma_{s'}>0$ depends only on $s'$. Its sides match the original cells up to permutation. Vertices in different blowup sides cannot use the same original cell, and there are exactly $s'$ cells. Choose $L$ first so that $L\gamma_{s'}\xi>2$, then choose $\delta$, then fix the cells. Each side now supplies at least $t$ vertices meeting all cross-pair bounds. Taking $k_i$ from each gives an admissible set. [Nikiforov, Theorem 1](https://arxiv.org/abs/math/0703554)

It follows that, with probability tending to one over the full labels, the conditional probability of success over the subpools is at least $1/2$. Fix such labels. Choose an admissible set by a deterministic rule inside a successful subpool and condition on success. Its law $\nu$ has the following property for every set $J$ of $j$ sample vertices.
$$
 \nu(T\supseteq J)\le 2(\ell/\min_i N_i)^j.
 \tag{2}
$$
Indeed $J$ must have been included in the subpools. For $j_i$ prescribed vertices in one cell the inclusion probability is $(\ell)_{j_i}/(N_i)_{j_i}\le(\ell/N_i)^{j_i}$, using falling factorials (and probability zero for $j_i>\ell$). Subpool choices on different sides are independent. Conditioning costs at most two.

## The conditional second moment

With the full labels fixed, let $P_T$ be the conditional probability that $T$ is a clique in $U$. It is positive on the support of $\nu$. Put
$$
 Y=\sum_T \nu(T)\,\mathbf1_{\{T\text{ is a clique in }U\}}/P_T .
$$
Its conditional expectation is one. For two candidate sets the joint success probability divided by $P_TP_{T'}$ is the reciprocal of the product of edge probabilities on their intersection. This holds also for identical sets. For an intersection of size $j$ that reciprocal is at most $\exp(j(tC+O(1))/2)$ by (1), since the cost of its edges is at most $(d^\top Md-\sum_i d_iM_{ii})/2$. Conditional on the first set, (2) bounds the probability of an intersection of size $j\ge2$ by $2\binom tj(\ell/\min_iN_i)^j$. Overlaps of size zero or one contribute no covariance. Hence
$$
 \operatorname{Var}(Y\mid\text{labels})
 \le 2\sum_{j=2}^t\binom tj
 \left(\frac{\ell\,\exp((tC+O(1))/2)}{\min_iN_i}\right)^j=o(1).
$$
The factor in parentheses decays exponentially since $\xi+C/2<a$. Chebyshev's inequality gives a clique with probability tending to one. The label event itself has probability tending to one, completing the occurrence proof for $\Lambda<1$. Lean verifies the finite matrix bound with rounded quotas and the conditional-inclusion factor of two, taking the unconditional subpool inclusion bound as an input. [Finite Lean lemmas](GraphonOverlap.lean)

## The endpoint cases and almost-sure limit

If $\Lambda=1$, one color $U$ has $D_s(U)=1$ for every $s$. For every $d>0$ there is a positive-measure square with mean $1-U$ below $d/2$. To see this take $s$ large and a tuple with every off-diagonal $U$ arbitrarily close to one, then take equal disjoint small intervals around the tuple. Differentiation controls the off-diagonal rectangles and the diagonal rectangles have total relative weight $1/s$. For any $b>1$, Erdős–Szemerédi supplies a $d>0$ such that a large graph of edge density at most $d$ has a clique or independent set larger than $(2/\log b)\log m$ on $m$ vertices. With probability tending to one a fixed positive fraction of the sample falls in the square. The sparse edge density on that restricted sample converges in probability to its mean by the second moment, since edges on disjoint pairs are independent. Thus a monochromatic $K_t$ occurs with probability tending to one for every $b>1$. [Erdős and Szemerédi, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf)

For $\Lambda<1$ the first moment gives avoidance when $b<\Lambda^{-1/2}$, with probability of occurrence at most $\exp[-\Omega(t^2)]$, since $D_t(U)\downarrow D_\infty(U)\le\Lambda$. At equality the following finite bound handles the subleading term. Fix $s$ and use the partition and any positive off-diagonal tuple as in the construction above, with its lower thresholds $p_{ij}$. For any fixed $m$, shrink the cells so that among $m$ independent points per cell there is positive probability that all cross pairs satisfy their thresholds, by the union bound on $\binom s2m^2$ possible failures. The contribution within a side is at least $\eta$. This produces a positive-measure set of $sm$-tuples. Sending $m\to\infty$, then approximating the essential supremum at size $s$, gives
$$
 D_\infty(U)\ge\eta^{1/s}D_s(U)^{(s-1)/s}.
$$
This argument applies to either color (an identically zero tuple product gives a trivial bound). Let $\rho\downarrow\Lambda$. For $m$ sample vertices the expected number of monochromatic $K_t$ is at most
$$
 \frac{2}{t!}\left(\frac{m\Lambda^{t/2}}{\sqrt{1-\Lambda}}\right)^t .
$$
It tends to zero even at $m=\lfloor(\sqrt{1-\Lambda}/e)t\Lambda^{-t/2}\rfloor$, by Stirling's formula. For $\Lambda=1$ the exponential endpoint has only one sampled vertex.

For the stated avoidance tail above threshold, choose $\Lambda^{-1/2}<b'<be^{-c}$. The induced samples on disjoint blocks of $\lfloor(b')^t\rfloor$ vertices are independent and eventually each fails with probability at most $1/2$. This gives the claimed bound. On either strict side the error probabilities are summable in $t$. Apply Borel–Cantelli on the nested sample and use monotonicity of $H_n$ between successive $\lfloor b^t\rfloor$. Their logarithms have ratio tending to one. Taking countably many bases approaching the threshold proves the almost-sure limit, including divergence when $\Lambda=1$.

This also recovers the clique-density formula. The upper bound follows from $D_t$. On the occurrence side the expected number of monochromatic cliques is at least their occurrence probability, so the summed two-color clique density is at least $(1-o(1))/\binom{\lfloor b^t\rfloor}{t}$. Taking $\binom t2$-th roots and then sending $b\downarrow\Lambda^{-1/2}$ proves that their limit equals $\Lambda$. The earlier stability inequality $\Lambda^2\ge P(1-\Lambda)$, with $P=\|\max(W,1-W)\|_\infty$, therefore gives a strict improvement over the fair sampling rate whenever $W$ differs from the fair constant $1/2$ on a set of positive measure. The extremizing two-part examples there also give equality in the resulting bound on the typical clique rate. [Clique-density stability and sharp examples](GRAPHON_CLIQUE_STABILITY.md) · [Finite-host consequences and limitations](GRAPHON_SAMPLING_THRESHOLD.md)

## The first monochromatic clique in an infinite ordering

Let $\tau_t$ be the first prefix length containing a monochromatic $K_t$. The same almost-sure bounds give $\tau_t^{1/t}\to\Lambda^{-1/2}$. They also apply conditional on the graphon of any infinite vertex-exchangeable random coloring, since such a law is a mixture of fixed-graphon sampling laws. Thus the limiting base can be random under a mixture but lies in $[1,\sqrt2]$ almost surely. Every fixed value in that interval occurs for a constant graphon, by choosing its more likely color to have probability equal to the reciprocal square of the desired base. [Diaconis and Janson, Sections 5 and 6](https://arxiv.org/abs/0712.2749)

For the fair independent coloring this gives a direct comparison with the prize sequence. At each fixed $t\ge2$,
$$
 \mathop{\rm ess\,sup}\tau_t=R(t,t),\qquad
 \Pr\left[\lim_{t\to\infty}\tau_t^{1/t}=\sqrt2\right]=1.
$$
The first identity follows because every coloring on $R(t,t)-1$ vertices has positive probability and at least one such coloring avoids the clique. Every ordering contains one by length $R(t,t)$. Erdős #77 asks for the growth rate of these essential suprema. The almost-sure rate allows exceptional prefixes at each finite $t$. In fact a deterministic ordering can attain $\tau_t=R(t,t)$ along subsequences approaching both the lower and upper Ramsey rates. If the upper Ramsey rate exceeds $\sqrt2$, the set of orderings attaining that upper rate has probability zero under every vertex-exchangeable coloring law. [Nested extremizers realizing both rates](RICH_EXTREMIZER_COPIES.md#one-nested-chain-realizing-both-limiting-rates)

When $\Lambda<1$, the individual color clique numbers also have almost-sure limits after division by $\log n$. In color $U$ the limit is $2/\log(1/D_\infty(U))$. The same partition supplies $\eta>0$ inside each part, so $D_\infty(U)\ge\eta$. Apply the occurrence argument to a tuple approaching that color's own $D_s(U)$, and the avoidance argument to its own first moment.

## Limits of large finite Ramsey witnesses

Consider a sequence of finite colorings avoiding a monochromatic $K_h$ with orders $n_h\ge e^{a h}$ and $h\to\infty$. Pass to any subsequence with cut limit $W$. The density profiles in the CD3 bank imply the following explicit restrictions on the almost-sure first-hit base of a sample from $W$. These statements use the analytic bank theorem as an additional hypothesis.

| Host exponent $a$ | Profile index in nested.json | Density threshold $p$ | Certified exponent $z$ at ratio one | Interval for $\lim_t\tau_t^{1/t}$ |
| ---: | ---: | ---: | ---: | :--- |
| 1.2472 | 477 | 0.500049001 | 1.247197268618 | $[1/\sqrt{0.500049001},\sqrt2]$ |
| 1.24721613 | 475 | 0.500009001 | 1.247213786907 | $[1/\sqrt{0.500009001},\sqrt2]$ |

Indeed any vertex subset of size at least a fixed positive fraction of $n_h$ has both color densities below $p$ eventually. A denser color would give a monochromatic $K_h$ in that set once its size exceeds $\lceil C e^{zh}\rceil$, since $z<a$. This transfers to every positive-measure square $A^2$ of the cut limit: its mean in either color is at most $p$. For precision, after cut relabeling let each finite vertex be selected independently with probability equal to the fraction of its cell lying in $A$. The subset size divided by $n_h$ converges in probability to $|A|$, and its rescaled edge sum converges to the graphon's integral on $A^2$. The variance is $O(1/n_h)$ after scaling since disjoint vertex pairs are independent. A violation in the limit would give a violating finite subset. [Nested profiles](cd3/nested.json) · [Bank theorem and provenance](cd3/README.md) · [Cut convergence and sampling](https://arxiv.org/abs/math/0702004)

For any fixed $s$, localize a typical near-optimal tuple for $D_s(U)$ on disjoint equal-length intervals. On the square of their union the off-diagonal rectangles have total relative weight $1-1/s$. Their average tends to the arithmetic mean of the tuple's edge probabilities, which is at least their geometric mean. Nonnegativity on the diagonal rectangles yields $p\ge(1-1/s)D_s(U)$. Thus $\Lambda\le p$. In the second row the lower endpoint exceeds $1.41420083$. The finite hosts are taken to their limit before the sample threshold grows; a separate counting argument gives a quantitative finite-host comparison for specified ranges of proportional indices. [Finite-host sampling window](FINITE_HOST_SAMPLING_WINDOW.md)

Above the exact sampling threshold, vertex-disjoint cliques and resilience to sparse edge changes follow by controlling the candidate distributions in all large residual subsets. With a fixed finite list of types, allowing their weights to vary exponentially with the threshold changes the formula. [Clique packings and edge changes](GRAPHON_CLIQUE_PACKING_RATE.md) · [Varying type probabilities](VARYING_TYPE_SAMPLING.md)
