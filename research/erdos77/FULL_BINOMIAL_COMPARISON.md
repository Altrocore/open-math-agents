# Simultaneous comparisons after removing cliques of both colors

Let $N_{r,s}=R(r+1,s+1)-1$ be the largest order avoiding a red clique of size $r+1$ and a blue clique of size $s+1$. Thus $N_{0,s}=N_{r,0}=0$. Write $B_j$ for the piecewise linear interpolation of $d\mapsto\binom dj$ at nonnegative integers, with $\binom dj=0$ for $d<j$. Define
$$
 H_{r,j}(x)=B_j(rx)/\binom rj \quad(1\le j\le r),\qquad H_{r,0}(x)=1.
$$
The positive-order functions are nondecreasing and convex, with $H_{r,j}(0)=0$.

## What every largest coloring supplies

For each $r,s\ge1$, set $n=N_{r,s}$ and take any extremal coloring. There are numbers $x_v,y_v\in[0,1]$ indexed by the vertices, with $\sum_v(1-x_v-y_v)=1$ and $0\le1-x_v-y_v\le 1/\max(r,s)$ for every $v$, such that simultaneously
$$
 \frac{N_{r-j,s-l}}{n}\ \ge\
 \frac1n\sum_v H_{r,j}(x_v)H_{s,l}(y_v)
 \qquad(0\le j\le r,\ 0\le l\le s).                                  \tag{1}
$$

The extension property gives probability laws on red $r$-cliques and blue $s$-cliques with the same distribution $\mu$ of a uniform member. Put $x_v=\mu(N_R(v))$ and $y_v=\mu(N_B(v))$. Then $1-x_v-y_v=\mu(v)$, and a uniform member's probability of equaling $v$ is at most the reciprocal of the clique size in either law. [Lean proof for unequal clique sizes](CommonCliqueMarginals.lean)

Independently choose one clique of each color, then a uniform $j$-subset and $l$-subset of those cliques. For each target $v$, the mean fraction of red-clique vertices joined red to $v$ is $x_v$. Jensen gives a probability at least $H_{r,j}(x_v)$ that every selected red root sees it in red. The corresponding blue probability is at least $H_{s,l}(y_v)$. Independence permits multiplication for this fixed target. The surviving vertices avoid the two reduced clique thresholds, since any forbidden clique would extend with its matching roots. This proves (1), including empty selections. The same $\mu$ works for every pair of decrements. In particular, averaging the $x_v,y_v$ and applying Jensen to each pure decrement gives a single pair $\bar x+\bar y=1-1/n$ satisfying all the one-color binomial bounds. At equal caps the two pure comparisons have the same child order, so taking the larger of $\bar x,\bar y$ recovers the sharper diagonal estimate.

## A numerical table passing every mixed test

The numerical constraints in (1), including the bounds on the omitted mass per vertex, are compatible with lower and upper diagonal roots $\sqrt2$ and $8/3$. We prove this for the basic table in the linked construction. For $r,s\ge1$ it has entries
$$
 n_{r,s}=\max(rs,\lceil E(r,s)\rceil),\qquad
 E(r,s)=\exp\!\left[g\!\left(\log(B(r,s)/D(r,s))\right)-C\right],
$$
where $B(r,s)=\binom{r+s}r$, $D(r,s)=\max_{a\le r,b\le s} B(a,b)3^{-\min(a,b)}$ (including the axes), $g$ is nondecreasing and 1-Lipschitz with $g(0)=0$, and $C\ge\log 3$. Set the axis entries to zero. The choice of $g$ producing the two endpoints is given in the companion proof. The argument here uses only the basic table, before any optional boundary or lower-bound components are added. [Construction of the oscillating table](BROAD_COMPARISON_TABLE.md)

At each pair of positive caps we exhibit $x,y$ common to all $n=n_{r,s}$ formal vertices. We require $x+y=1-1/n$. Thus the omitted mass is $1/n\le1/\max(r,s)$.

If $n=rs$, choose $0\le x\le1-1/r$ and $0\le y\le1-1/s$ with this sum. Such a choice exists because $(r-1)(s-1)\ge0$. Then
$$
 H_{r,j}(x)H_{s,l}(y)
 \le \frac{\binom{r-1}j}{\binom rj}\frac{\binom{s-1}l}{\binom sl}
 =\frac{(r-j)(s-l)}{rs}\le\frac{n_{r-j,s-l}}n .
$$
This covers the first positive rows, where $\log(B/D)\le\log 3$.

In the other case $r,s\ge2$. Put $p=r/(r+s)$, $q=s/(r+s)$. For interior child coordinates, monotonicity of $D$ and the increment bound on $g$ give
$$
 \frac{E(r-j,s-l)}{E(r,s)}
 \ge\frac{B(r-j,s-l)}{B(r,s)}
 =\frac{(r)_j(s)_l}{(r+s)_{j+l}}
 \ge\frac{(r)_j}{(r+s)_j}\frac{(s)_l}{(r+s)_l},
$$
where $(a)_i$ denotes the falling factorial. Indeed the positive increment of $\log(B/D)$ is at most that of $\log B$, and a nonpositive increment can only improve the comparison. To bound the first pure ratio, draw $r$ objects from a population with $r$ marked and $s$ unmarked objects. The number of marked draws has mean $rp$. Counting its marked $j$-subsets and applying Jensen gives $(r)_j/(r+s)_j\ge H_{r,j}(p)$. The other pure ratio is handled by interchanging the two populations.

Take $x=(1-1/n)p$ and $y=(1-1/n)q$. Convexity at zero supplies a factor $1-1/n$ for each nonzero decrement, and $n-1\le E(r,s)$. These facts give (1) for every interior child. For $j=l=0$ the inequality is an equality. If a child is on an axis, the corresponding factor vanishes because $rp\le r-1$ and $sq\le s-1$ for $r,s\ge2$. This completes the construction.

In the actual coloring the same neighborhood relation generates all the numbers $x_v,y_v$ and all the common neighborhoods. The table supplies numerical witnesses for (1) separately at each pair of caps. The mixed tests leave open whether one can eliminate oscillation by requiring the induced colorings themselves to agree under repeated restrictions.

The finite replay computes the exact mixed expectations on the five- and seventeen-vertex Paley colorings. It also checks every mixed decrement through caps 15 on the integer table with $g(x)=x$ and $C=\log 3$. Run it with `python3 -I verify_mixed_decrements.py`. [Exact finite replay](verify_mixed_decrements.py)
