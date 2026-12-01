# Cross-scale tests from Ramsey products and clique deletions

Write $N(r,s)=R(r+1,s+1)-1$ for the largest order with red and blue clique caps $r,s$. Joining two graphs in blue adds their blue caps and takes the maximum of their red caps. The red join exchanges the roles. A lexicographic product replaces each outer vertex by a copy of the inner graph, retaining the outer colors between copies. Both clique caps multiply. Thus true orders satisfy
$$
N(r,s+t)\ge N(r,s)+N(r,t),\qquad
N(ru,sv)\ge N(r,s)N(u,v),
$$
and the transposed join. The join already excludes a previously constructed oscillating table. Here is a different table which passes all these lower tests together with the finite upper tests from clique sampling. [Failure of the earlier table](MONOCHROMATIC_SPECTRUM.md) · [Sampling inequalities for actual Ramsey numbers](WEIGHTED_SPINE_TRANSFER.md)

**Theorem.** There exists a symmetric, nondecreasing integer table $X$ satisfying both joins and all lexicographic product inequalities, $rs\le X(r,s)<\binom{r+s}{r}$ on positive caps, and the following comparison for every $1\le j\le r$, $1\le l\le s$. With $n=X(r,s)$, $u=(j-1)/r$, $v=(l-1)/s$,
$$
u+(1-u)(X(r-j,s)/n)^{1/j}
 +v+(1-v)(X(r,s-l)/n)^{1/l}\ \ge\ 1-1/n. \tag{1}
$$
It also passes the stronger diagonal hypergeometric comparison below. Nevertheless the lower and upper limits of $X(k,k)^{1/k}$ are $\sqrt2$ and $8/3$. The diagonal eventually exceeds any fixed multiple of $k2^{k/2}$. This is an obstruction to a deduction using these inequalities alone. The entries are numerical. For example, at each fixed positive red cap they grow only linearly as the blue cap tends to infinity, and therefore do not recover the known off-diagonal Ramsey numbers in the higher fixed rows.

## Construction

Set $B(r,s)=\binom{r+s}{r}$. Put $T(r,s)=B(r,s)/(rs-1)$ for $r,s\ge2$, and $T=1$ elsewhere. Define
$$
D(r,s)=\max_{0\le i\le r,\ 0\le j\le s}T(i,j)3^{-\min(i,j)},\qquad S=T/D.
$$
Both $T$ and $S$ are nondecreasing in each coordinate. For an increment from $r$ to $r+1$, with $r,s\ge2$, the ratio of $T$ is
$$
\frac{r+s+1}{r+1}\frac{rs-1}{(r+1)s-1}.
$$
It is nondecreasing in $s$ and at least one at $s=2$. Across $r=1$ the ratio for $s\ge2$ is $(s+1)(s+2)/(2(2s-1))$, which is nondecreasing on the integers starting at two. Each new candidate in the maximum for $D$ thus increases by at most the full ratio of $T$, and the damping exponent cannot decrease. The old candidates satisfy the same upper bound. This proves the assertion about $S$, and $1\le S(r,s)\le3^{\min(r,s)}$.

Put $b=\ln(8/3)$, $L=\ln(\sqrt2)/b$, and
$$
h(x)=L+(1-L)\frac{1+\sin(\ln\ln(e^e+x))}{2},\qquad
g(x)=\int_0^x h(y)\,dy .
$$
Then $g$ is increasing, $1$-Lipschitz, and $g(x)\ge Lx$. For a sufficiently large fixed $c\ge\ln3$ put
$$
K(r,s)=\max\{1,\exp(g(\ln S(r,s))-c)\},\qquad
X(r,s)=\max\{rs,\lceil(rs-1)K(r,s)\rceil\}
$$
on positive caps, and $X=0$ on the axes. The choice of $c$ for the product inequality is given below. The first positive row and column equal the grid $rs$. Whenever $X>rs$ write $P=rs-1$ and $E=P\exp(g(\ln S)-c)$. Then $X=\lceil E\rceil$, and $E\le e^{-c}B$ since $D\ge1$. This proves the claimed binomial upper bound, using $rs+1\le B$ on grid entries by Vandermonde's identity.

## Decrements

For a positive child $(r-j,s)$ with $r-j,s\ge2$, its unrounded exponential term divided by $E$ is at least $B(r-j,s)/B(r,s)$. Indeed the decrement in $g(\ln S)$ is at most the decrement in $\ln T$, and multiplication by the corresponding $P$ recovers $B$. The integer child is at least its unrounded term. For a child at cap one its grid value $s$ suffices, since $E\le B/3$ and $3s\ge s+1$. The same argument applies in the transposed direction.

For $j<r$, the $j$th root of the binomial ratio is at least $(r-j+1)/(r+s-j+1)$ by the falling product. Substituting into $u+(1-u)(B(r-j,s)/B(r,s))^{1/j}$ gives a lower bound $r/(r+s)$, since $(r-j+1)(r+s)\le r(r+s-j+1)$. At $j=r$, the term $1-1/r$ is already at least $r/(r+s)$ if $r,s\ge2$. Now multiply the resulting red and blue bounds by $E/\lceil E\rceil$ to account for rounding. Their sum is at least $1-1/n$. At grid centers each term is at least $1-1/r$ or $1-1/s$, respectively, by Bernoulli's inequality for the unexhausted decrement. The sum suffices also on the boundary because $(r-1)(s-1)\ge0$. This proves (1), in particular its Pascal special case $j=l=1$.

Let $B_j(x)$ interpolate the integer values $\binom{x}{j}$ linearly. At every sufficiently large diagonal index,
$$
X(r-j,r)\ \ge\ X(r,r)\frac{B_j((1-1/X(r,r))r/2)}{\binom rj}.
$$
Indeed the diagonal is eventually above grid by the growth estimate below. For positive children the preceding ratio bound applies. For a uniform sample of $r$ out of $2r$ points of which precisely $r$ are red, Jensen's inequality on its red count gives $B_j(r/2)/\binom rj\le (r)_j/(2r)_j$. The latter is the binomial predecessor ratio. Since $E\ge X-1$, convexity from $B_j(0)=0$ handles rounding. The right side is zero at the exhausted child for $r\ge2$.

The same table passes the simultaneous two-color tests even when both decrements are positive. Use $H_{r,j}(x)=B_j(rx)/\binom rj$ for $j>0$ and $H_{r,0}=1$. At each center there is one pair $x+y=1-1/n$ such that $X(r-j,s-l)\ge nH_{r,j}(x)H_{s,l}(y)$ for every $j,l$. At grid centers take $x\le1-1/r$ and $y\le1-1/s$ with the stated sum. The product of the two factors is then at most $(r-j)(s-l)/(rs)$.

At centers above grid take $p=r/(r+s)$, $q=s/(r+s)$, $x=(1-1/n)p$ and $y=(1-1/n)q$. For a child with both caps positive, the bound by $E$ times the joint binomial ratio follows by decreasing the coordinates in turn, or by using its grid value if a final cap is one. This ratio is $(r)_j(s)_l/(r+s)_{j+l}$, at least the product of $(r)_j/(r+s)_j$ and $(s)_l/(r+s)_l$. Sampling without replacement from $r$ marked and $s$ unmarked points, as in the diagonal argument, bounds each factor below by $H_{r,j}(p)$ or $H_{s,l}(q)$. Convexity at zero and $E\ge n-1$ give the result whenever at least one decrement is positive. On axis children the corresponding factor vanishes since $rp\le r-1$ and $sq\le s-1$ for $r,s\ge2$. With no decrements it is an equality. These constant numerical weights meet the per-vertex omitted-mass bound as well, since $1/n\le1/\max(r,s)$. [Derivation of the mixed tests for actual extremizers](FULL_BINOMIAL_COMPARISON.md)

## Growth along the diagonal

On the square of side $k$, symmetry and monotonicity in the long coordinate imply $D(k,k)\le(3/2)^{k+1}$ by summing $\binom{k+a}{a}3^{-a}$ over $a\ge0$. Conversely the single candidate $a=\lfloor k/2\rfloor$, $j=k$, gives $\ln D(k,k)\ge k\ln(3/2)-O(\ln k)$ by Stirling's formula, including the polynomial divisor in $T$. Hence $\ln S(k,k)=bk+O(\ln k)$. For every fixed $z>0$, $h(zx)-h(x)\to0$. Dominated convergence in $g(x)/x=\int_0^1 h(zx)\,dz$ gives $g(x)/x-h(x)\to0$. Along $x=\ln S(k,k)$ the argument of the sine tends to infinity with increments tending to zero. Thus the two limiting roots are $\exp(Lb)=\sqrt2$ and $\exp(b)=8/3$. The phases also differ by $o(1)$ between $k$ and $\lfloor\lambda k\rfloor$ for each fixed $\lambda>0$.

More precisely, $T(k,k)\ge c_1 4^k/k^{5/2}$ for an absolute $c_1>0$. The upper bound on $D$ and $g(x)\ge Lx$ yield $X(k,k)\ge c_2 k^{2-5L/2}2^{k/2}$ for a constant $c_2>0$. Since $L<2/5$, this contains the polynomial prefactor in the classical diagonal lower bound. [Spencer's lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

## Joins and products

Split a positive coordinate into two positive summands, keeping the other fixed. The parent has $P=P_1+P_2+1$, with $K\ge\max(K_1,K_2)\ge1$. When both child values exceed their grids, $PK\ge P_1K_1+P_2K_2+1$, which absorbs the two ceilings. The bonus above the grid is $\max(0,\lceil P(K-1)\rceil-1)$, nondecreasing in each coordinate. If just one child has a bonus, the parent supplies it as well, and the grids add exactly. This proves both join inequalities.

Write $m=\min(r,s)$. There are constants $d>0$ and $m_0$ with $g(\ln S(r,s))\ge d m$ for $m\ge m_0$, by monotonicity and the diagonal estimate. Also $g(\ln S(r,s))\le m\ln3$. If one input to a product equals its grid, iterating the two joins makes the required number of copies of the other input.

If both inputs exceed their grids, then $m_i>c/\ln3$. Choose $c$ sufficiently large that $c/\ln3\ge m_0$ and
$$
d m_1m_2-c \ \ge\ (m_1+m_2)\ln3+\ln4
\quad\text{for all }m_i\ge c/\ln3 .
$$
Such a choice exists: once $d c/\ln3>\ln3$ the minimum difference is at both lower endpoints, where the quadratic term dominates. The target has minimum cap at least $m_1m_2$, and its multiplier is at least $4K_1K_2$. Each positive input obeys $X_i\le r_i s_i K_i$ because $K_i\ge1$. The product target's $P=r_1r_2s_1s_2-1$ is at least half its grid in this case. Its exponential term therefore already covers $X_1X_2$. This completes the proof for every product and consequently for all finite iterations of the joins and products.

The finite regression uses a rational multiplier in place of $g$ and tests the inequalities exactly on a small grid where many entries exceed $rs$. The proof above supplies the infinite construction. [Finite replay](verify_ramsey_table_joins.py)
