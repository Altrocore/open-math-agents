# Uniform sampling of cliques in largest Ramsey colorings

Write $N_{r,s}=R(r+1,s+1)-1$. A coloring with red and blue clique sizes at most $r,s$ is *largest* if it has $N_{r,s}$ vertices. A fractional perfect red $K_t$-factor assigns nonnegative weights to red $t$-cliques so that the total through each vertex is one. Equivalently there is a probability distribution on these cliques for which a uniform member of a sampled clique is a uniform vertex of the entire graph.

**Theorem.** Every largest coloring has a fractional perfect red $K_t$-factor for every $t\ge2$ with $t(t-1)\le r$. The same holds in blue with $s$ in place of $r$. More generally, a deficit in a fractional packing gives an explicit way of constructing a larger coloring with the original caps.

At diagonal parameters there is a second conclusion for linearly growing $t$. For every fixed $\epsilon>0$, at all sufficiently large indices where $M_k/M_{k-1}\ge1+\epsilon$, in **every** coloring of order $M_k=R(k,k)-1$ a single color has a fractional perfect $K_{\lfloor .12k\rfloor}$-factor after **every** deletion of up to $\epsilon M_k/[3(1+\epsilon)]$ vertices. Here and below the colorings at $M_k$ avoid monochromatic $K_k$. The color may depend on the coloring. Such indices have positive lower density for every $0<\epsilon<\sqrt2-1$.

## Turning a fractional deficit into new vertices

Take any nonempty coloring of order $n$ at caps $r,s$. Put $q=\lfloor r/(t-1)\rfloor$ and suppose $q\ge t$. Let $\nu$ be the largest total weight of a fractional packing of red $t$-cliques with incident weight at most one at each vertex. Then
$$
       N_{r,s}\ \ge\ n+\left\lceil(q-1)(n-t\nu)\right\rceil.          \tag{1}
$$
In fact the lower bound can be realized or exceeded by a single deletion and cloning operation on the given coloring.

By finite linear programming duality $\nu$ is the minimum of $\sum_v y_v$ over nonnegative vertex weights for which every red $t$-clique has weight at least one. Set $w_v=1-t y_v$ for a minimizer. All red $t$-cliques have nonpositive $w$-sum, $w_v\le1$, and $\sum_v w_v=n-t\nu\ge0$. For $0<z<1$ put
$$
       S_z=\{v:w_v>z\},\qquad D_z=\{v:w_v<-z/(t-1)\}.
$$
Delete $D_z$ and replace each vertex of $S_z$ by $q$ pairwise red clones. Keep one copy of every other retained vertex and use the old colors between different classes. A red clique of the retained graph meeting $S_z$ has size at most $t-1$. Otherwise choose a $t$-subset containing the high vertex. Its weight strictly exceeds $z-(t-1)z/(t-1)=0$. A red clique meeting a cloned class therefore has size at most $q(t-1)\le r$ in the new graph. Every blue clique uses at most one vertex per class, so its projected clique has the same size. Both caps hold.

The net gain is $g(z)=(q-1)|S_z|-|D_z|$. Integrating over $0<z<1$ gives
$$
 \int_0^1 g(z)\,dz
 \ \ge\ (q-1)\sum_v (w_v)_+ -(t-1)\sum_v(-w_v)_+
 \ \ge\ (q-1)(n-t\nu).
$$
The truncation at one can only reduce the negative contribution. Some interval between the finitely many weight thresholds realizes at least the ceiling of this bound, since the gain is an integer. Equation (1) follows. At largest order it forces $t\nu=n$. The packing saturates every vertex because its incident weights sum to $t\nu$ and each is at most one. This proves the first theorem. For example, red cap six guarantees an exactly uniform red triangle sample. If a candidate with that cap has a fractional triangle packing leaving five units of vertex capacity unused, the operation gains at least ten vertices.

The same argument gives a stability estimate for a candidate with $n=N_{r,s}-d$. There is a fractional red $K_t$-packing leaving total uncovered vertex capacity at most $d/(q-1)$. Lean verifies the uniform-marginal theorem at the actual integer $R(r+1,s+1)-1$. Its proof constructs the clone graph, checks both clique caps and derives uniformity by threshold averaging and finite convex separation. The quantitative linear programming estimate (1) is a written proof. [Formal theorem at the classical Ramsey number](RamseyUniformFactor.lean) · [Threshold averaging and separation](ThresholdClone.lean) · [Finite examples of the enlargement](verify_clique_factors.py)

## A degree test for proportional clique sizes

For $t\ge2$ let $b_t=R(t,s+1)-1$ and $D_R(t,s)=(t-1)b_t+b_{t-1}$, with $R(1,s+1)=1$. In any graph of blue cap $s$ and minimum red degree at least $D_R(t,s)$, the red $t$-cliques admit a fractional perfect factor.

If the factor fails, the dual weight $w$ above has strictly positive sum. Its positive vertices contain no red $K_t$ and hence number at most $b_t$. Choose a vertex $v$ of greatest weight $W>0$. Among its red neighbors with weight strictly greater than $-W/(t-1)$ there is no red $K_{t-1}$, since that clique together with $v$ would have positive sum. There are at most $b_{t-1}$ such neighbors. If $d_R(v)\ge D_R(t,s)$, the remaining red neighbors contribute negative mass at least $(t-1)b_t W/(t-1)=b_t W$. This covers all positive mass, a contradiction. The blue version interchanges the colors.

For a diagonal host of order $n$ and caps $k-1,k-1$, let $m=M_{k-1}$. Write $\delta_R,\delta_B$ for its two minimum degrees and $D=D_R(t,k-1)$. Choose $v$ with minimum red degree and $u$ with minimum blue degree. The set $N_B(v)\cap N_R(u)$ avoids a monochromatic $K_{k-1}$, by extending it with the root of its color. Its size is at least $n-\delta_R-\delta_B-2$, including when $u=v$. Hence
$$
                  \max(\delta_R,\delta_B)\ge (n-m-2)/2.              \tag{2}
$$
Choose a color attaining the maximum. After deleting any $d$ vertices, its minimum degree drops by at most $d$. Whenever
$$
                         2(d+D)\le n-m-2,                             \tag{3}
$$
every remaining nonempty graph has a fractional perfect $K_t$-factor of this same color. The choice works simultaneously for all $d,t$ obeying (3).

There is also a test for both colors on the full host. Each vertex has red and blue degree at least $n-1-N_{k-1,k-2}$, since a neighborhood in either color has one cap reduced. If this degree bound is at least $D+d$, **both** colors have the factor after every deletion of at most $d$ vertices.

Putting $t=\lfloor .12k\rfloor$, the published Lu–Wang profile has $f(.12)<.344<(\log 2)/2$. Its off-diagonal bound and monotonicity give $D\le\exp[(.344+o(1))k]$. The random-coloring lower bound gives $M_k\ge\exp[((\log2)/2-o(1))k]$. Thus $D=o(M_k)$ exponentially. At the jumps in the theorem $n-m\ge n\epsilon/(1+\epsilon)$, so (3) applies to the advertised deletion fraction. The classical binomial upper bound suffices if $.12$ is replaced by $.10$. [Lu and Wang, Section 2](https://arxiv.org/html/2609.14525v1#S2) · [Rational check of the profile](verify_weighted_spines.py)

For $1<b<\sqrt2$ fix an eventual constant $C$ bounding all consecutive ratios, for example $23.4581$ from the weighted comparison. If $J$ ratios among the first $K$ are at least $b$, telescoping yields $\log M_K\le K\log b+J\log(C/b)+O(1)$. The classical lower bound therefore gives lower density at least $\log(\sqrt2/b)/\log(C/b)>0$. Moreover at indices admitting an extremizer with neither factor, (2) and the degree test give $M_k-M_{k-1}\le2D+2$. The logarithms of the consecutive ratios over **all** these indices have finite sum, since $(2D+2)/M_{k-1}$ decays exponentially. This identifies indices carrying the exponential growth. The rates on the other indices still have to be determined. [Consecutive-ratio bound](WEIGHTED_SPINE_TRANSFER.md)

For a concrete choice, take $b=6/5$. The lower density is greater than $11/200=5.5\%$, since $2^{100}/b^{200}>(23.4581/b)^{11}$. At those jumps the larger minimum degree is at least $n/12-1$. Since $2/25<1/12$ and $D=o(n)$, the same color still has a fractional perfect $K_{\lfloor .12k\rfloor}$-factor after **any deletion of up to eight percent** of the vertices for all sufficiently large such $k$.

## One induced graph with both factors

At every index, one can find a **single** induced subgraph supporting both colors' perfect fractional factors after a bounded loss. In a coloring at caps $r,s$ let $D_*=\max(D_R(t,s),D_R(t,r))$ and fix an integer deletion allowance $L\ge0$. If some vertex has red degree less than $D_*+L$, retain its blue neighbors. This loses at most $D_*+L$ vertices, including the vertex itself, and decreases the blue cap by one. Make the symmetric move at a vertex of small blue degree. The process stops when both minimum degrees are at least $D_*+L$, or reaches the empty graph once a cap is zero. At most $r+s$ steps can be taken. When $n>(r+s)(D_*+L)$ the resulting nonempty graph $W$ has at least $n-(r+s)(D_*+L)$ vertices. After up to $L$ further arbitrary deletions from $W$, both remaining minimum degrees are at least $D_*$ and hence both colors have the factor.

In particular every diagonal extremizer has a common induced subgraph missing at most $\exp[(.344+o(1))k]$ vertices on which **both** colors admit an exactly uniform $\lfloor .12k\rfloor$-clique sample (take $L=0$). Alternatively take $L=\lfloor n/k^2\rfloor$. The retained order is $n-O(n/k)$, and both factors survive every further deletion of up to $L$ vertices. One can even prescribe $m$ distinct roots and one desired color per root. If $(m-1)t\le L$, cover them by pairwise disjoint $t$-cliques in their respective colors. At each step omit the previous cliques and reserve the other uncovered roots. At most $(m-1)t$ vertices are unavailable, and a perfect fractional factor in the requested color puts the chosen root in at least one clique.

The argument also applies to nonextremal hosts of sufficient order. The corresponding statement for cliques of the maximum size $k-1$ on an entire extremizer remains open in general. The near-largest examples in the companion note show the distinction matters. [Connected saturated colorings with concentrated top cliques](CONNECTED_CLIQUE_MARGINALS.md)

## Exact tests at maximum clique size

For each of the 203 entries in McKay's five maximum-order catalogues for $(3,4),(3,5),(3,6),(3,7),(3,9)$ we also verified the stronger property of uniform vertex marginals for cliques of the **full** allowed size in both colors. The verifier checks the input hashes, forbidden-clique absence and exact rational vertex sums independently of the search for the weights. The classification of graphs in these catalogues comes from the source. The examples demonstrate the stronger conclusion at these finite parameters. [McKay's catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Offline verifier](verify_catalogue_factors.py) · [Rational certificates](certificates/uniform_clique_catalogue.json)
