# Random crossing-diagonal bits on a masked grid

On the grid $[M]\times[M]$, assign one independent fair color $B_{\{u,v\},\{x,y\}}$ to each unordered row pair and unordered column pair. Use it on both diagonals of their rectangle. Color edges sharing a row or column arbitrarily. A matching clique uses each occupied row and column once, so it depends only on the random bits.

**Extremal grid theorem.** Take $M=R(k,k)-1$ and give every row and column any coloring avoiding monochromatic $K_k$. With probability tending to one, the largest red clique and largest blue clique in the entire grid each have order $4\log_2 M+O(\log\log M)$. This holds simultaneously for all choices of the individual row and column colorings. The proof includes the uniform lower bound below and a weighted four-cycle estimate for the upper bound.

**Theorem.** With probability tending to one as $M\to\infty$, every mask of size $n\ge8M\log_2 M$ contains a matching clique of each color of size at least
$$
\left\lfloor 2\log_2 n-2\log_2\log_2 n-12\right\rfloor .
$$
For any fixed mask of size $n$, the probability of a matching clique larger than $2\log_2 n-2\log_2\log_2 n+O(1)$ tends to zero as $n\to\infty$. In particular the full grid has largest matching clique of each color of size $4\log_2 M-2\log_2\log_2 M+O(1)$ with high probability.

## Exact probability for a prescribed set

View a set $S$ of $s$ cells as the edge set of a bipartite incidence graph. Let $d_z$ be its vertex degrees on both sides, and let $C_4(S)$ count its four-cycles. The number of independent mixed-edge bits used by $S$ is
$$
q(S)=\binom s2-\sum_z\binom{d_z}{2}-C_4(S).
$$
The degree sum removes the pairs sharing a coordinate. A bit appears twice exactly when all four cells of its rectangle are present, so each four-cycle removes one further constraint. For fixed axis colors, the probability of a prescribed color on the whole set is $2^{-q(S)}$ if all its axis edges already have that color, and zero otherwise.

## Uniform lower bound over masks

Fix one mask of size $n\ge8M\log_2 M$ and one target color. Write $u=\log_2 n$ and $t=\lfloor 2u-2\log_2 u-12\rfloor$. Set $D=n-2(t-1)M$. For large $M$, uniformly in $n$, we have $D\ge n/3$. Indeed, $2(t-1)M/n\le4M\log_2 n/n$, which decreases with $n$ in this range and is $1/2+o(1)$ at the smallest allowed $n$.

Let $F_t$ be the number of $t$-matchings in the mask. A greedy ordered selection gives $F_t\ge D^t/t!$. For any prescribed $a$ cells with distinct rows and columns, a uniform $t$-matching contains all of them with probability at most
$$
\frac{(t)_a}{D^a},
$$
where $(t)_a$ is the falling factorial. Deleting the prescribed cells injects the matching family that contains them into the family of $(t-a)$-matchings. Each $(t-a)$-matching has at least $D^a$ ordered extensions, and each $t$-matching appears in exactly $(t)_a$ such extensions.

Fix a $t$-matching $P$ and take an independent uniform $t$-matching $Q$. Let $J=|P\cap Q|$, and let $X$ count pairs of cells in $P$ for which $Q$ contains the two opposite-diagonal cells. The two matchings share exactly $\binom J2+X$ random bits. Distinct opposite-diagonal swaps are disjoint in rows and columns and avoid the common cells, since $Q$ is a matching. Choosing the $j$ common cells and $\ell$ disjoint swaps prescribes $j+2\ell$ cells of $Q$. Thus
$$
\mathbb E\!\left[\mathbf1_{\{J=j\}}\binom X\ell\right]
\le \binom tj\frac{(t)_j}{D^j}\left(\frac{t^4}{D^2}\right)^\ell.
$$
Here there are at most $t^{2\ell}$ ways to choose the swaps, and $(t)_{j+2\ell}\le(t)_j t^{2\ell}$.

Each matching uses $\binom t2$ distinct bits. Let $\mu=F_t2^{-\binom t2}$ be the expected count of matchings in the target color. Let $\Delta$ sum the joint success probabilities over ordered pairs of distinct matchings sharing at least one bit. Janson's lower-tail bound gives probability at most $\exp[-\mu^2/(2(\mu+\Delta))]$ of no success. It applies to either color by regarding precisely the bits of that color as present. [Janson, *Poisson approximation for large deviations*](https://doi.org/10.1002/rsa.3240010209)

Set $v=t^2/D$ and $A_j=\binom tj(t)_j D^{-j}2^{\binom j2}$. For $j\ge2$, expand $2^X=\sum_{\ell\ge0}\binom X\ell$. For $j=0,1$ a pair contributes to the dependency sum only when $X\ge1$, and $2^X\le2(2^X-1)$ there. The preceding overlap estimate gives
$$
\frac{\Delta}{\mu^2}\le
\frac{\sum_{j=2}^t A_j+2(1+v)v^2}{1-v^2}.
$$
Counting identical matchings in this upper bound can only enlarge it.

For $2\le j\le\lfloor3u/2\rfloor$, bound $A_j$ by $2^{\binom j2}v^j$. The logarithm of this bound is convex in $j$, and at $\lfloor3u/2\rfloor$ it is $-\Omega(u^2)$. Applying convexity from $j=3$ bounds the sum on this range by $2v^2+O(tv^3)$. For $\lfloor3u/2\rfloor\le j<t$ the exact ratio
$$
\frac{A_{j+1}}{A_j}=\frac{(t-j)^2\,2^j}{(j+1)D}
$$
is greater than two for large $M$. The remaining sum is at most $2A_t$, and
$$
\mu^{-1}\le A_t=t! D^{-t}2^{\binom t2}
\le \left(\frac{t2^{(t-1)/2}}{D}\right)^t
\le (6\cdot2^{-6.5})^t=o(n^{-3}).
$$
Consequently $\mu^{-1}+\Delta/\mu^2=O(t^4/n^2)$ uniformly in the mask. Janson bounds the failure probability by $\exp[-\Omega(n^2/(\log M)^4)]$. There are at most $\binom{M^2}{n}\le\exp[O(n\log M)]$ masks of size $n$. The sum over sizes and both colors tends to zero, proving the simultaneous assertion.

For the upper bound on a fixed mask, take $t_+=\lceil 2u-2\log_2 u+4\rceil$. The first moment is at most $n^{t_+}2^{-\binom{t_+}{2}}/t_+!\le(e n\,2^{-(t_+-1)/2}/t_+)^{t_+}=o(1)$. The needed mask size in the simultaneous lower bound has the right order. A mask supported on $\lfloor c\log_2 M\rfloor$ full rows, with fixed $0<c<2$, has order $\Theta(M\log M)$ and cannot contain a matching of size $(2-o(1))\log_2 M$.

## A matching leading upper bound for all cliques

Suppose the incidence graph of a $t$-set has $v$ nonisolated vertices on both sides together and maximum degree at most $t/2$. Write $W=\sum_z\binom{d_z}{2}$ and let $C_4(z)$ count four-cycles through $z$. For one vertex $z$, let $c_{zy}$ count its common neighbors with another vertex $y$ on the same side. Then
$$
C_4(z)=\sum_{y\ne z}\binom{c_{zy}}2
\le\frac{d_z-1}{2}\sum_{y\ne z}c_{zy}
\le \frac{(d_z-1)(t-d_z)}2,
$$
since the last sum counts edges to neighbors of $z$ other than the edges at $z$ itself. Give vertex $z$ weight $\lambda_z=(t-2d_z)/(2(t-d_z))\ge0$. The four degrees on any cycle sum to at most $t+4$, since only its four edges have both ends on that cycle. Also $d_z/(t-d_z)\le2d_z/t$, so the weights on any four-cycle sum to at least $1-4/t$. It follows that
$$
(1-4/t)C_4(S)\le \sum_z\lambda_z C_4(z)
\le \frac{t(2t-v)}4-W .
$$
Each four-cycle uses two opposite pairs of edges, and each such pair determines at most one cycle, giving $C_4(S)\le t^2/4$. Substitution in the exact bit count yields
$$
q(S)\ge tv/4-3t/2.
$$

The [Lean proof](CrossingBitBound.lean) checks the local weight calculation, the four-vertex weight bound, the sum over all degrees and the final inequality from the stated incidence estimates. The underlying graph counts and the probability estimates are proved here.

Suppose each individual row and column is given any $K_k$-avoiding coloring. Every monochromatic $t$-set has maximum incidence degree at most $k-1$. Put $L=\log_2 M$ and take $t=\lceil\max(2k,4L+64\log_2 L)\rceil$. For any fixed numbers of occupied rows and columns with sum $v$, there are at most $M^v t^{2t}$ possible sets. If $v>t/4$, the bit bound gives a first-moment exponent at most
$$
-(t/4-L)v+2t\log_2 t+3t/2 .
$$
For $t\le8L$ its leading negative term is at least $4t\log_2 L$ in magnitude and absorbs the other terms. For $t>8L$ that magnitude is at least $t^2/32$. If $v\le t/4$, the maximum degree is at most $v$ and $W\le t^2/4$. Each mixed bit occurs at most twice, so $q(S)\ge(\binom t2-W)/2\ge t^2/8-t/4$. The exponent in this case is at most $-t^2/16+O(t\log t)$ because $Lv\le t^2/16$. A union bound over the two colors and at most $t^2$ pairs of support sizes rules out any set of maximum incidence degree at most $k-1$ whose mixed edges all have one color. This event depends only on the mixed bits and therefore holds simultaneously for all such axis colorings. The individual rows and columns may even be colored after the mixed bits are revealed.

## Consequence for extremal factors

For $M=R(k,k)-1$, the classical random-coloring first moment gives $M\ge c k2^{k/2}$ for some absolute $c>0$, so $4L+64\log_2 L\ge2k$ eventually. Combining the upper bound on all cliques with the lower bound on matching cliques gives a largest clique of each color of size $4\log_2 M+O(\log\log M)$ with high probability. The construction preserves any prescribed extremal axis colorings. In the regime $\log_2 M=(1/2+o(1))k$, this gives a product on $M^2$ vertices with clique cap $2k+o(k)$.

If $M=R(k,k)-1\ge2^{(1/2+\delta)k}$ for fixed $\delta>0$, then for sufficiently small fixed $\eta>0$ every mask of order at least $M^{2-\eta}$ contains a monochromatic $K_{2k}$ of each color with high probability. The lower bound has leading term at least $2(2-\eta)(1/2+\delta)k>2k$. The masks may depend on all sampled bits and on the factor colorings. Thus independent fair bits with the crossing-diagonal constraint cannot produce a $2k$-avoider in this range by deleting all but such a mask. The result concerns independent bits and leaves open constructions using other laws. [Fixed coordinate rules and masks](COORDINATE_PRODUCT_MASKS.md)

The same obstruction holds in at least one color for **any exchangeable law on the rectangle bits**, meaning invariance under every permutation of the rectangle indices. To see this, put $P=\binom M2^2$ and condition fair bits on exactly $\lfloor P/2\rfloor$ bits of a specified color. The conditioning event has probability at least $1/(P+1)$ because it is a mode of the binomial distribution. The preceding Janson and union estimates give total failure $o(1/(P+1))$, so the uniform assertion over all masks survives conditioning. In an exchangeable law, conditional on the color counts, the indices of a majority color form a uniformly random subset of size at least $\lfloor P/2\rfloor$. Its uniformly sampled subset of size $\lfloor P/2\rfloor$ has the conditioned fair law. Adding indices preserves all matching cliques in that color. This includes arbitrary common biases and sampling an exact color count without replacement. Permutation invariance here is over all rectangle indices, a stronger symmetry than invariance under row and column relabeling.

The [finite replay](verify_crossing_bits.py) tests the mixed-bit count and its deterministic lower bound on every nonempty subset of a four-by-four grid. It also checks the shared-bit count for every ordered pair of equal-size matchings on that grid.
