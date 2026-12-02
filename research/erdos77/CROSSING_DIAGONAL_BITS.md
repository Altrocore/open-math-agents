# Random crossing-diagonal bits on a masked grid

On the grid $[M]\times[M]$, assign one independent fair color $B_{\{u,v\},\{x,y\}}$ to each unordered row pair and unordered column pair. Use it on both diagonals of their rectangle. Color edges sharing a row or column arbitrarily. A matching clique uses each occupied row and column once, so it depends only on the random bits.

**Extremal grid theorem.** Take $M=R(k,k)-1$ and give every row and column any coloring avoiding monochromatic $K_k$. With probability tending to one, the largest red clique and largest blue clique in the entire grid each have order $4\log_2 M+O(\log\log M)$. This holds simultaneously for all choices of the individual row and column colorings. The proof includes the uniform lower bound below and a weighted four-cycle estimate for the upper bound.

**Sharp retention theorem.** With high probability one can keep at least $(1-o(1))(2/e)k2^k$ vertices and avoid a monochromatic $K_{2k}$ for every admissible coloring of the rows and columns, using the same vertex set for all of them. If $M=o(2^k)$, the largest number of vertices one can keep is $(1+o_{\mathbb P}(1))(2/e)k2^k$, even when the axis colors and retained vertices are chosen together after all random bits are visible.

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

## Masks of order $M_k^2/k$ on the full Ramsey sequence

Let $M=M_k=R(k,k)-1$. For every fixed $C>e$, with high probability every mask of size at least $n=\lceil CM^2/k\rceil$ contains both a red and a blue matching $K_{2k}$. This includes every subsequence on which the Ramsey root tends to $\sqrt2$. The coefficient agrees with the earlier project result for a square with independent colors on its two diagonals.

It suffices to consider masks of size exactly $n$. Put $t=2k$, $u=\log_2 n$, and $D=n-2(t-1)M$. The ordered-extension and overlap bounds above apply, with $D^{-t}=(1+o(1))n^{-t}$ since $t^2M/n=O(k^3/M)=o(1)$. Spencer's lower bound $M\ge(\sqrt2/e-o(1))k2^{k/2}$ guarantees $n\ge n_0=(1+\epsilon)(2/e)k2^k$ for some fixed $\epsilon>0$. [Spencer, *Ramsey's theorem—A new lower bound*](https://doi.org/10.1016/0097-3165(75)90071-0)

The diagonal term at $n_0$ satisfies
$$
t!\,n_0^{-t}2^{\binom t2}
 \sim \sqrt{2\pi t}\,(1+\epsilon)^{-t}2^{-k}.
$$
Thus for fixed $0<\delta<\min(1,2\log_2(1+\epsilon))$ the quantity $n^{1+\delta}A_t$ tends to zero. Indeed $A_t=(1+o(1))t!n^{-t}2^{\binom t2}$, and after multiplication by $n^{1+\delta}$ it is bounded by the expression at $n_0$ up to a factor $1+o(1)$.

For $2\le j\le\min(t,\lfloor3u/2\rfloor)$, convexity of $\binom j2+j\log_2(t^2/D)$ again gives a sum at most $A_2+O(t(t^2/n)^3)$ by starting the convexity bound at $j=3$. Its other endpoint has exponent $-\Omega(k^2)$, including when the endpoint is $t<\lfloor3u/2\rfloor$. If the range above $\lfloor3u/2\rfloor$ is nonempty, the ratio $A_{j+1}/A_j$ is greater than two there and the remaining sum is at most $2A_t$. Including the opposite-diagonal swaps yields
$$
\frac{\mu+\Delta}{\mu^2}=O\!\left(\frac{t^4}{n^2}+A_t\right)=O(n^{-1-\delta}).
$$
Janson's inequality gives a failure probability $\exp[-\Omega(n^{1+\delta})]$ per mask and color. Since $\binom{M^2}{n}\le\exp[O(n\log k)]$, a union bound proves the assertion.

Along any sequence with $M=o(2^k)$, the same proof gives both colors in every mask of size $n=\lceil(1+\epsilon)(2/e)k2^k\rceil$ for each fixed $\epsilon>0$. At this size $D/n=1-o(1)$, and $t\log(n/D)=o(k)$, so replacing $n$ by $D$ in the diagonal term loses $\exp(o(k))$. The fixed slack $(1+\epsilon)^{-t}$ still gives $A_t=O(n^{-1-\delta})$ for a fixed $\delta>0$. All other overlap and union estimates apply at this size, with mask entropy at most $O(n\log M)$.

**Rectangle-bit packings.** If $C>\sqrt2 e$, the same event can require at least $(1/2-o(1))n^2/t^4$ matching $K_t$'s of each color in every mask, with their rectangle-bit sets pairwise disjoint. Choose $\epsilon$ above so that $1+\epsilon>\sqrt2$. Stirling and the same monotonicity give $n^2 A_t=o(1)$. The common-cell case $j=2$ contributes at most $A_2=(1+o(1))t^4/n^2$. The case $j=0$ with one opposite-diagonal swap contributes at most another $A_2$, since the first swap can be chosen in $\binom t2$ ways and its two cells cost at most $(t)_2/D^2$. The joint probability factor for this one shared bit is two. All other terms are $o(t^4/n^2)$ by the overlap bounds. Hence $(\mu+\Delta)/\mu^2\le(2+o(1))t^4/n^2$. The second contribution accounts for the difference from the packing bound in the independent off-axis model.

For a fixed mask and color, let $Z$ be the largest number of present cliques with pairwise disjoint bit sets. If $X$ counts present cliques and $Y$ counts ordered pairs sharing a bit, including identical pairs, Turán's bound gives $X^2\le ZY$. Cauchy–Schwarz then gives $\mathbb EZ\ge\mu^2/(\mu+\Delta)$. At most $\binom n2$ independent bits are relevant to this mask, and changing one bit changes $Z$ by at most one. Bounded differences gives probability at most $\exp[-\Omega(n^2/t^{10})]$ that $Z$ falls more than $n^2/t^5$ below its mean. This again permits a union bound over all masks and both colors. Each changed rectangle bit can remove at most one clique of a fixed packing. [McDiarmid, *On the method of bounded differences*](https://doi.org/10.1017/CBO9781107359949.008)

For comparison, a uniform inequality $R(2k,2k)\ge C_0R(k,k)^2/k$ with $C_0>2e$ would imply $\liminf_k R(k,k)^{1/k}>\sqrt2$. To see this, choose $a<\sqrt2/e$ with $C_0a>2\sqrt2$. Spencer's bound allows $R(j,j)\ge ajb^j$ on a sufficiently large finite interval $[K,2K]$ for some $b>\sqrt2$ close enough to $\sqrt2$ that $C_0a>(2+1/K)b$. Monotonicity and the proposed inequality propagate that bound at both $j=2m$ and $j=2m+1$. Taking any $C$ strictly between $e$ and $C_0$, the mask theorem rules out obtaining the required large avoiders from typical outputs of the fair rectangle model.

## A retained set that works for every axis coloring

Set $t=2k$ and $a=\lfloor(t/e)2^{t/2}\rfloor$. For a uniform ordered sample of $t$ distinct cells, let $r,s$ count its distinct row and column labels and write $J=2t-r-s$. A partition of the $t$ positions by row equality and another by column equality determine the degrees and four-cycles. Under independent uniform sampling with replacement, any fixed pair of equality partitions has probability at most $M^{-J}$. Conditioning on distinct cells multiplies this upper bound by at most $1+O(t^2/M^2)$. We sum only partitions representing distinct cells. Write $W$ for the number of pairs sharing a row or a column.

If every degree is at most $t/4$, the weights in the four-cycle proof are at least $1/3$. Thus $4 C_4/3\le tJ/4-W$. Also $W\le tJ/8$, because $\sum_z(d_z-1)=J$. Together they give
$$
W+C_4\le 7tJ/32.
$$
Encode each block of equal positions by edges joining its least position to every other position in the block. The two partitions use $J$ tagged edges in total, among fewer than $t^2$ possible edges tagged by coordinate. This encoding is injective. For $J\ge1$ the total weighted contribution is bounded by a geometric series with ratio $t^2 2^{7t/32}/M=o(1)$, since $M\ge c k2^{k/2}$ for some fixed $c>0$. The term $J=0$ contributes at most one.

Suppose some degree exceeds $t/4$, while every degree is less than $k$. The weighted proof gives $W+C_4\le tJ/4+t$. Specify the side and positions of a large block of size $d>t/4$, with at most $2^{t+1}$ choices in total. The remaining partition edges have number $b=J-(d-1)$ and at most $(t^2)^b/b!$ choices. Since $2^{t/4}/M\le 1/(ck)$, the contribution from these pairs of partitions, before the distinct-cell normalization, is at most
$$
2^{2t+1}(ck)^{1-t/4}\exp(t^2/(ck))=o(1).
$$
Consequently the uniformly sampled distinct cells satisfy
$$
\mathbb E\big[\mathbf1_{\{\max_z d_z<k\}}2^{W+C_4}\big]\le1+o(1).
$$

Choose $a$ distinct cells uniformly, independently of all rectangle bits. A candidate is a $t$-set with maximum degree less than $k$ whose mixed bits are all one color. By the exact bit count and the last expectation, the expected number of candidates is at most
$$
(2+o(1))\binom at 2^{-\binom t2}=O(a/t^{3/2}),
$$
where the last estimate follows from Stirling's formula. With high probability there are $o(a)$ candidates. Delete one vertex from each candidate to obtain the common retained set. Every monochromatic $K_t$ under an admissible axis coloring would have been a candidate. The joint success probability in the cells and rectangle bits tends to one, so the probability over rectangle bits alone that such a set exists tends to one. Combining this lower bound with the preceding upper bound at $(1+\epsilon)a$ proves the sharp retention theorem when $M=o(2^k)$.

The [finite replay](verify_crossing_bits.py) tests the mixed-bit count and its deterministic lower bound on every nonempty subset of a four-by-four grid. It also checks the shared-bit count for every ordered pair of equal-size matchings on that grid.
