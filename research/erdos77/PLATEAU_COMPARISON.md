# A plateau in the Ramsey join and decrement comparisons

There is a symmetric, nondecreasing integer table $X(r,s)$ satisfying the joins, lexicographic products, Pascal upper recurrence for $X+1$, and the one-color and simultaneous two-color clique decrement inequalities of [Joins and decrements](JOINS_AND_DECREMENTS.md). Its diagonal lower and upper limiting roots are $\sqrt2$ and $2$. It has increasing integer sequences $h_j,n_j$ such that
$$
\frac{n_j}{h_j}\longrightarrow2,
\qquad X(h_j,h_j)^{1/h_j}\longrightarrow2,
\qquad X(n_j,n_j)^{1/n_j}\longrightarrow\sqrt2,
$$
while
$$
\log X(n_j,n_j)-\log X(h_j,h_j)\longrightarrow\log4 .
$$
Thus those comparisons allow a return from root $2$ to root $\sqrt2$ with only a bounded increase in log order. Here $X$ is a numerical table of caps.

A second construction addresses the bounds used to obtain [1.847 between two low values](CHECKPOINT_GAPS.md). The mixed-clique and dependent-random-choice rate comparisons admit profiles that reach $2^{4/5}$ in every interval between consecutive powers of two, with root $\sqrt2$ at both endpoints. The oscillations in these constructions concern numerical profiles. Establishing how actual Ramsey roots behave requires more information. [General extension and dyadic example](#a-sharper-dyadic-obstruction-for-the-mixed-upper-recurrences)

## Replacing the phase

Use the functions $T,D,S$ and the table construction in [Joins and decrements](JOINS_AND_DECREMENTS.md). Write
$$
b=\log(8/3),\qquad L=\frac{\log\sqrt2}{b},\qquad
\beta=\frac{\log2}{b}=2L.
$$
In particular $0<L<\beta<1$. The referenced estimates give
$$
\log S(k,k)=bk+O(\log k).
$$
Choose an increasing sequence of integer indices $h_j$ so that $x_j=\log S(h_j,h_j)>0$ and
$$
x_{j+1}>\frac{2x_j}{1-\beta}.
$$
This is possible because the diagonal estimate tends to infinity. Define for $x\ge0$
$$
g(x)=\max\left\{Lx,\ \sup_j\min\{x-(1-\beta)x_j,\ \beta x_j\}\right\}.
$$
Each term in the supremum grows with slope one up to $x_j$ and stays constant thereafter. At any fixed $x$ the sufficiently late terms are negative, so the maximum is attained. Taking the maximum preserves monotonicity and the common Lipschitz constant one. Moreover $Lx\le g(x)\le\beta x$. For $x\le x_j$ this upper bound on the $j$th term is equivalent to $(1-\beta)(x-x_j)\le0$. For $x\ge x_j$ it follows from $\beta x_j\le\beta x$.

On $[x_j,2x_j]$ the $j$th term equals $\beta x_j$. The linear lower bound is at most $2Lx_j=\beta x_j$ throughout the interval. Earlier terms are bounded by their strictly lower terminal values. For every later index $i>j$ and $x\le2x_j$, the linear part $x-(1-\beta)x_i$ is negative by the separation condition. Therefore $g(x)=\beta x_j$ on the entire interval.

## Carrying over the numerical constraints

On positive caps set
$$
K(r,s)=\max\{1,\exp(g(\log S(r,s))-c)\},
\qquad
X(r,s)=\max\{rs,\lceil(rs-1)K(r,s)\rceil\},
$$
and set $X=0$ on the axes. Choose the constant $c$ sufficiently large as in the product proof in the reference. The join proof uses monotonicity of $K$. The decrement proofs use monotonicity and the Lipschitz bound for $g$ to bound changes in $g(\log S)$ by the corresponding changes in $\log T$. The product proof uses a positive uniform linear lower bound on $g(\log S(r,s))$ in $\min(r,s)$ for large minimum cap, and the upper bound $g(\log S(r,s))\le\min(r,s)\log3$. The former follows here from $g\ge Lx$, monotonicity of $S$, and its diagonal rate. The latter follows from $g\le\beta x\le x$ and $S(r,s)\le3^{\min(r,s)}$. Thus the same proofs apply. Differentiability and the slow oscillation of the original phase enter only its proof of the old diagonal limits. The same polynomial-margin lower bound above the classical random-coloring scale survives because $g\ge Lx$.

## Integer endpoints

Choose $n_j$ as the largest integer $k$ with $\log S(k,k)\le2x_j$. Monotonicity and the diagonal estimate make this finite and give $n_j/h_j\to2$. Indeed for any fixed $\varepsilon>0$, the two integer indices nearest $(2-\varepsilon)h_j$ and $(2+\varepsilon)h_j$ satisfy strict opposite comparisons with $2x_j$ for large $j$. Both $\log S(h_j,h_j)$ and $\log S(n_j,n_j)$ lie in $[x_j,2x_j]$. Therefore the exponential factor in $X$ at both diagonal entries equals $\exp(\beta x_j-c)$, and the maximum with the grid is inactive for large $j$. The ceiling contributes relative error tending to zero. It follows that
$$
\frac{X(n_j,n_j)}{X(h_j,h_j)}
=(1+o(1))\frac{n_j^2-1}{h_j^2-1}\longrightarrow4 .
$$
Similarly $\log X(h_j,h_j)/h_j\to\beta b=\log2$ and $\log X(n_j,n_j)/n_j\to\beta b/2=\log\sqrt2$. The global bounds $Lx\le g(x)\le\beta x$ show these are the corresponding diagonal endpoints.

For actual orders, the classical random-coloring lower bound already forces linear log growth from a subsequence with root tending to $\sqrt2$ to any fixed larger index ratio. It gives that growth by the target lower bound and yields no larger exponential order. Monochromatic joins add orders, and a lexicographic product that preserves one source witness at a fixed target index ratio can have only a bounded multiplier from its other factor. The plateau proves a limitation of these scalar constraints together with the cited decrements. It leaves open a stronger lower transfer using further properties of actual largest colorings.

## Mixed-clique and dependent-random-choice comparisons

There is a further obstruction for the upper recurrences in [DOUBLING](DOUBLING.md). Let $\ell=\tfrac12\log2$. Take any nondecreasing function $g$ on $[0,\infty)$ with Lipschitz constant at most $\log2$ and $\ell z\le g(z)\le(\log2)z$. In this section the thresholds are real and the quantities are logarithmic rates. Set
$$
E(x,y)=g(\min(x,y)),\qquad x,y\ge0.
$$
Both the continuous comparisons and their finite-grid versions used in DOUBLING permit this profile. This is a statement about compatibility with the recurrences. The profile by itself need not meet off-diagonal lower bounds.

For the mixed-clique comparison it suffices to use neighborhood masses $1/2,1/2$. On the finite grid choose the bin containing $1/2$, whose two lower mass bounds are both at most $1/2$. For a red decrement $h<px$ at mass $p\le1/2$, the cost in DOUBLING is
$$
H(h,x-h)-H(h,px-h)
=\int_0^h \log\frac{x-v}{px-v}\,dv
\ge h\log2.
$$
There is the same bound for the blue decrement. The Lipschitz bound on $E$ is enough to absorb the two costs, including when one decrement is zero. The mixed comparison maximizes over bins, so one such bin suffices.

For the red density sweep, write $d\in(0,1)$ for the red degree cutoff. If $d>1/2$, the blue descent cost $-\log(1-d)$ is greater than $\log2$ per unit and absorbs the blue-coordinate loss. On a grid the prior blue entry has exactly one grid interval of decrement and the accumulated sweep cost gives the same inequality. If $d\le1/2$, the pivot-clique terminal bound is at least $E$ by the red cost estimate above. For the dependent-random-choice terminal bound, write $A=E(s,y)$, $B=E(x-s,y)$ and $I=\int_{x-s}^x E(w,y)\,dw$, where $0<s<x$. There is nothing to prove if $E(x,y)\le\max(A,B)$. Otherwise $s\le y$, since $s>y$ would give $A=E(x,y)$. In that case $A\ge\ell s$. The Lipschitz estimate gives
$$
E(x,y)-B\le s\log2,qquad E(x,y)-I/s\le s(\log2)/2\le A.
$$
Thus $(E(x,y)-A)(E(x,y)-B)\le I\log2\le I\log(1/d)$. This is exactly the condition that the terminal upper bound does not cut below $E(x,y)$. The grid proof replaces $I$ by an upper right sum with the current cell cap at its last endpoint. Monotonicity gives the same inequality whenever that cap is at least $E(x,y)$. Swapping the colors handles the other density sweep.

One can retain the full classical biased-random lower profile off the diagonal. For each $0<p<1$, put
$$
E_p(x,y)=\min(\alpha x,\beta y),\qquad
\alpha=\tfrac12\log(1/p),\quad \beta=\tfrac12\log(1/(1-p)).
$$
For its mixed comparison use masses $p,1-p$, or a grid bin giving lower bounds on both masses. Their decrement costs are at least $2\alpha h$ and $2\beta t$, respectively. For the red sweep at $d>p$, the blue descent costs at least $2\beta$ per unit. For $d\le p$, the red pivot cost is at least $2\alpha$ per unit. In the dependent-random-choice argument the estimates are $E_p-B\le\alpha s$ and $E_p-I/s\le\alpha s/2$. If the test is active, $E_p>A$ forces $A=\alpha s$, so the product is at most $I\alpha\le I\log(1/d)$. The transposed sweep again follows by exchanging colors.

All the upper expressions here are nondecreasing in the input bounds, including the integral or right sum, the prior entry and the current cap. For example, the dependent-random-choice terminal bound is the larger root of $(z-A)(z-B)=I\log(1/d)$ and increases with $A,B,I$. Therefore the pointwise supremum
$$
\max\left\{E(x,y),\sup_{0<p<1}E_p(x,y)\right\}
$$
also passes the comparisons. Each $E_p$ is the rate of the ordinary biased first-moment lower construction and hence is at most the classical Pascal upper exponent $H(x,y)$. Also $E(x,y)\le H(x,y)$, since $H(x,y)\ge2\min(x,y)\log2$. The two-color diagonal of the supremum remains $g(x)$, since $\sup_p E_p(x,x)=\ell x$. This adds the classical biased lower profile and classical directional upper bound. It makes no assertion about every sharper off-diagonal estimate.

For example, set $g(2^j)=\ell 2^j$ at each dyadic point for integer $j$. From $m=2^j$ to $3m/2$, increase linearly with slope $\log2$, and from $3m/2$ to $2m$ hold constant. Set $g(0)=0$. Every dyadic checkpoint has root $\sqrt2$, yet the diagonal limsup is $2^{2/3}$, attained in rate at $3m/2$. This profile and its biased-random enlargement pass the stated comparisons even with all the dyadic checkpoints prescribed. Other increasing sequences can support wider plateaus and larger high roots. For instance, replace the fixed peak $\beta$ in the preceding trigger construction by peak rates $a_j\uparrow\log2$ with $a_j>\ell$, use ramp slope $\log2$ and take trigger locations far enough apart that the next ramp is still negative at twice the preceding trigger location. The resulting profile returns to $\ell$ after plateaus of ratios $a_j/\ell\to2$.

## One integer table for both sets of comparisons

The original finite join, product and decrement comparisons can also hold on the same table whose logarithmic rate profile passes the mixed-clique and dependent-random-choice tests. For this statement take any constant $c_0$ with $\ell<c_0<\log2$ and choose the phase on threshold units to satisfy $\ell z\le g(z)\le c_0z$ and the Lipschitz bound $c_0$. Use the original $T(r,s)$ and the original construction of $X$, now with
$$
K(r,s)=\exp\bigl([g(\min(r,s))-C]_+\bigr)
$$
in place of the multiplier involving $S$, and $C$ sufficiently large.

For a short-coordinate increment from $r-1$ to $r\le s$, with $r$ large,
$$
\frac{T(r,s)}{T(r-1,s)}
=\frac{r+s}{r}\frac{(r-1)s-1}{rs-1}
\ge2(1-2/r).
$$
Its logarithm eventually exceeds $c_0$. The increment of $\log K$ is zero on a long-coordinate increment and is at most $c_0$ on a short-coordinate increment. Taking $C$ large makes any increments at small minimum cap inactive. Thus every increment of $\log K$ is bounded by the corresponding increment of $\log T$. Also $T(r,s)\ge T(a,a)$ at $a=\min(r,s)$, and $T(a,a)$ grows faster than $\exp(c_0a)$, so all entries above the grid can be chosen to have $3K(r,s)\le T(r,s)$. These are the binomial-ratio properties used in the original decrement proof, including when a decrement reaches a small cap. The joins use monotonicity of $K$. The product proof still applies because $g(\min(r,s))$ has a positive linear lower bound and is at most $\min(r,s)\log3$.

At scale $m$, the normalized logarithm of this integer table differs by $o(1)$ from $g(m\min(x,y))/m$ on fixed positive rescaled thresholds $(x,y)$. The rescaled phase has the required Lipschitz and lower bounds, so its mixed-clique and dependent-random-choice profile is compatible as proved above. This simultaneous statement for the integer table concerns its rate profile for the latter recurrences. The biased-random enlargement is a separate continuous profile. It is available without changing the diagonal, but has not been included in the integer table.

To keep every dyadic checkpoint low with this single table, increase from $g(m)=\ell m$ with slope $c_0$ until $m(1+\ell/c_0)$, then hold the value $2\ell m$ through $2m$. Its diagonal peak root tends to $2^{2/3}$ as $c_0$ increases to $\log2$. This shows a gap between a conclusion of convergence from dyadic low checkpoints and what these comparisons alone can imply about numerical tables.

## A sharper dyadic obstruction for the mixed upper recurrences

The continuous and finite-grid upper comparisons allow a wider class of diagonal profiles. Take any nondecreasing function $g$ with Lipschitz constant $4\ell$ and $\ell z\le g(z)\le2\ell z$. The extension
$$
E(x,y)=\min\{2\ell\min(x,y),\,g((x+y)/2)\}
$$
is nondecreasing and symmetric. It has Lipschitz constant $2\ell$ in each coordinate, satisfies $\ell\min(x,y)\le E(x,y)\le2\ell\min(x,y)$, and equals $g$ on the diagonal. We show that any symmetric nondecreasing profile with these bounds and coordinate Lipschitz constants passes the mixed-clique and dependent-random-choice comparisons.

The mixed-clique and pivot-clique cost estimates above still apply, as does the blue-descent branch when $d>1/2$. In the remaining dependent-random-choice test, $d\le1/2$, the preceding integral estimate still applies for $s\le y$. When $s>y$, put $z=(x-s)/y$, $A=E(s,y)$, $B=E(x-s,y)$ and $I=\int_{x-s}^x E(w,y)\,dw$. If the test is active, then the lower and upper bounds on $E$ and the red Lipschitz estimate give
$$
\frac{E-A}{\ell y}\le\min(1,2z),\qquad
\frac{E-B}{\ell y}\le2-\min(z,1),\qquad
\frac{I}{\ell y^2}\ge\int_z^{z+1}\min(w,1)\,dw .
$$
The last integral is $1/2+z-z^2/2$ for $z\le1$ and one thereafter. Twice its value minus the product of the first two upper bounds is $(1-z)^2$ for $0\le z\le1/2$, $-1+3z-z^2\ge1/4$ for $1/2\le z\le1$, and one for $z\ge1$. Thus $(E-A)(E-B)\le2\ell I\le I\log(1/d)$. The same proof covers the finite grids by the right endpoint sum comparison and covers the other color by symmetry.

On each dyadic interval $[m,2m]$, take
$$
g(z)=\min\{2\ell m,\,\ell m+4\ell(z-m)\}.
$$
The pieces join continuously, obey $\ell z\le g(z)\le2\ell z$, and extend to zero by continuity. All dyadic checkpoints have root $\sqrt2$, while the peak root is $2^{4/5}$ at $z=5m/4$. This is sharp within the coordinate-Lipschitz class with these checkpoints. Monotonicity and the two coordinate Lipschitz bounds force the same upper envelope on the diagonal across each dyadic interval. Dividing it by $z$ gives its maximum at the switch between the two branches.

Taking the pointwise maximum with the classical biased-random lower profile preserves the comparisons and leaves the diagonal unchanged, as above. The new profile also lies below the classical directional upper exponent $H(x,y)$. This is a barrier for the mixed-clique and dependent-random-choice recurrences, including their finite rate grids. The exact integer table in the preceding section is a separate construction with the smaller dyadic peak.

Lean checks the polynomial comparison for $s>y$, the sharp normalized dyadic exponent $8/5$, its unique maximizing argument $5/4$, and the identity of the extension on the diagonal. The construction and the application to the recurrences are proved above. The integer replay independently compares an upper enclosure of the dyadic example with every one of the 90,000 positive entries of the computed Ramsey grid. [Lean certificates](CheckpointGap.lean) · [Grid comparison](checkpoint_gaps.hpp)

## Including stronger off-diagonal lower bounds

The same obstruction survives Bradač's fixed-ratio lower bound. Let $p_0=1-1/\sqrt2$ and take the supremum $J(x,y)$ of
$$
\min\{x\log(1/p),y\log(1/(1-p))\}
$$
over $0<p\le p_0$ and $1-p_0\le p<1$. Each component passes the comparisons by the preceding argument for the biased profiles with the factor $1/2$ removed. Indeed, writing $\alpha=\log(1/p)$ and $\beta=\log(1/(1-p))$, the mixed-clique costs cover the coordinate slopes $\alpha,\beta$. For a density cutoff $d>p$ the blue descent covers $\beta$. For $d\le p$ the pivot cost covers $\alpha$ and the active dependent-random-choice product is at most $I\alpha\le I\log(1/d)$. Each component lies below $H(x,y)$. If $p\ge x/(x+y)$ use the first branch of the minimum, and otherwise use the second. Restricting the biases ensures $J(x,x)=\ell x$.

For $x\le y$, put $C=y/x$ and $C_0=\log(1/p_0)/\ell$. Throughout $1\le C\le C_0$ one has **$J(x,y)=\ell y$**. The bias $p_0$ attains it. Smaller biases give at most $\ell y$ and the opposite biases give at most $\ell x$. For $C>C_0$ the maximum occurs at the unique $p_C<p_0$ where $\log(1/p_C)=C\log(1/(1-p_C))$. This follows by intersecting the decreasing and increasing branches of the minimum. Hence $J=x\log(1/p_C)$. In this range it is twice the optimized biased first-moment exponent. In the smaller range that first-moment exponent is at most $\ell y$, since its optimizing bias is at most $1/2$.

Bradač's Theorem 1.4 gives the fixed-ratio lower exponent $\ell(2x-x^2/y)$. For $C\le C_0$ this is at most $\ell y$ because $(y-x)^2\ge0$. For $C>C_0$, the bias $p_0$ alone gives $x\log(1/p_0)>2\ell x$. As $C\to\infty$, setting $v=\log(1/p_C)$ gives $C=v/[-\log(1-e^{-v})]$ and hence $v/\log C\to1$. Thus $J$ also has the leading scale $x\log C$ of Theorem 1.3 at large aspect ratios. These comparisons concern exponential rates. [Bradač, Theorems 1.3 and 1.4](https://arxiv.org/html/2605.28793v3#S1)

Taking the pointwise maximum of $J$ with the dyadic profile preserves all the indicated upper comparisons and keeps the peak $2^{4/5}$. In the cone $1\le C\le C_0$, any uniform directional lower rate strictly above $\ell y$ would already imply $\liminf_k\log r_k>\ell$ for the actual diagonal by monotonicity. Thus lower estimates on individual rays in that cone cannot discard this numerical example while remaining consistent with the classical diagonal lower endpoint.
