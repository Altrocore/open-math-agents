# An oscillating table satisfying the finite Ramsey decrement inequalities

Use clique-cap indices and put $N(r,s)=R(r+1,s+1)-1$, so $N$ vanishes on the axes. Fix any integer strip width $w\ge1$. There is a symmetric, coordinatewise nondecreasing integer table $X$ with the following properties.

* $X=N$ when $\min(r,s)\le w$, and $X(r,s)\ge N(r,s)/4^{\min(r,s)}$ everywhere. At positive caps $X\ge rs$.
* For every $1\le j\le r$, $1\le l\le s$, putting $u=(j-1)/r$, $v=(l-1)/s$ and $n=X(r,s)$ gives
  $$
  u+(1-u)\left(\frac{X(r-j,s)}n\right)^{1/j}
   +v+(1-v)\left(\frac{X(r,s-l)}n\right)^{1/l}\ge1-\frac1n.       \tag{1}
  $$
  In particular $X+1$ satisfies the Pascal upper recurrence. At all sufficiently large equal caps it also satisfies the sharper one-color hypergeometric estimate below.
* The lower and upper limits of $X(k,k)^{1/k}$ are $\sqrt2$ and $8/3$. For each fixed $\lambda>0$, the normalized logarithms at $k$ and $\lfloor\lambda k\rfloor$ differ by $o(1)$, uniformly for $\lambda$ in compact subintervals of $(0,\infty)$.
* Every finite upper bound $R(r+1,s+1)\le\lceil C\exp(a(r+1)+b(s+1))\rceil$ with $C\ge1$, $a,b\ge0$ and $a+b\ge\ln3$ holds for $X+1$ with the same constants. The table also satisfies the biased first-moment and Bradač lower estimates specified below.

This gives a scalar obstruction to deducing convergence from all the finite inequalities (1), even with upper root greater than two. Only the numerical consequences of the upper bounds enter this statement. A coloring realizing a comparison entry would be additional information. [Finite inequalities for actual Ramsey orders](WEIGHTED_SPINE_TRANSFER.md#independent-decrements-of-both-thresholds) · [Earlier comparison with upper bounds](COMPARISON_TABLE.md)

## A binomial lower bound for both decrement terms

Write $B(r,s)=\binom{r+s}{r}$. Suppose $1\le j<r$. The geometric mean $(B(r-j,s)/B(r,s))^{1/j}$ is at least its smallest falling-product factor, $(r-j+1)/(r+s-j+1)$. Consequently
$$
 u+(1-u)\left(\frac{B(r-j,s)}{B(r,s)}\right)^{1/j}\ge\frac r{r+s}, \tag{2}
$$
since $(r-j+1)(r+s)\le r(r+s-j+1)$. For $j=r$ and $r,s\ge2$, even with child entry zero the term $1-1/r$ is at least $r/(r+s)$, since $s(r-1)\ge r$. Apply the transposed calculation to $l$. The two lower bounds sum to one.

To retain (2) under a cap on the size of the entries, define
$$
 D(r,s)=\max_{a\le r,\ b\le s} B(a,b)3^{-\min(a,b)},\qquad
 F(r,s)=\ln\frac{B(r,s)}{D(r,s)} ,
$$
where the maximum includes zero indices. We have $0\le F\le(\ln3)\min(r,s)$. Both $D$ and $F$ are nondecreasing in each coordinate. Indeed, on passing from $r$ to $r+1$, each new term in $D$ is at most $B(r+1,s)/B(r,s)$ times the corresponding old term at $(r,b)$: the factor $(r+1+b)/(r+1)$ only increases with $b$, and the damping can only increase in the denominator. Old terms already satisfy this growth bound. Interchange $r,s$ for the other coordinate. Also a coordinate increment of $F$ is at most the corresponding increment of $\ln B$ by monotonicity of $D$.

The largest term of $D(k,k)$ has the form $B(a,k)3^{-a}$ with $0\le a\le k$. Summing over all $a\ge0$ gives the upper bound $(3/2)^{k+1}$. The term at $a=\lfloor k/2\rfloor$ and Stirling's formula give $(3/2)^{k+o(k)}$ as a lower bound. Thus $F(k,k)/k\to b_*:=\ln(8/3)$.

Set $L=\ln(\sqrt2)/b_*$. Let $g(x)=\int_0^x h(y)\,dy$ with
$$
 h(y)=L+(1-L)\frac{1+\sin(\ln\ln(e^e+y))}{2}.
$$
This $g$ is nondecreasing and $1$-Lipschitz. For fixed $z>0$, $h(zx)-h(x)\to0$, uniformly for $z$ in any fixed compact interval away from zero. Integrating $h(zx)$ on $0<z<1$ by dominated convergence gives $g(x)/x=h(x)+o(1)$. At $x=F(k,k)$ the phase differs by $o(1)$ from $\ln\ln(e^e+b_*k)$, an unbounded increasing sequence with vanishing increments. This proves the asserted lower and upper limits and the fixed-factor stability for the normalized logarithm of $\exp(g(F(k,k)))$.

One can also prescribe a finite nondecreasing $\Lambda(k)\ge1$ tending to infinity and obtain uniform stability over $k\le m\le k\Lambda(k)$. Replace the sine phase in $h$ by the slowly increasing knot interpolation in the earlier construction, choosing its window factor at argument $x$ to be $5\Lambda(\lceil3x\rceil)$ for $x\ge1$. It has $x|\phi'(x)|\to0$, preserving $g(x)/x=h(x)+o(1)$. Since $F(k,k)/k\to b_*$ with $1/2<b_*<2$, throughout the prescribed window $F(m,m)$ lies between $x=F(k,k)$ and $4x\Lambda(\lceil2x\rceil)$ for large $k$. The phase oscillation there tends to zero by the knot construction (which works for real starting arguments as well). The slow variation and both diagonal endpoints therefore coexist even on the prescribed growing windows. [Choice of phase knots](COMPARISON_TABLE.md#a-prescribed-range-of-index-factors-growing-without-bound)

On positive caps put $Y=\lceil E\rceil$ with $E=\exp(g(F)-c)$ and $c=(w+1)\ln3$. Set $Y=0$ on the axes. When $r,s\ge2$, each unrounded positive-predecessor ratio is at least its binomial ratio, by the increment bounds on $F$ and $g$. Put $\tau=E/Y\le1$. After rounding, the $j$th root of the ratio is at least $\tau$ times the binomial root since $\tau^{1/j}\ge\tau$. Thus the first term in (1) is at least $\tau r/(r+s)$ by (2), including the exhausted case. The second is at least $\tau s/(r+s)$. Their sum is at least $\tau\ge1-1/Y$. On the first positive rows and columns $Y\le1$ and we will use the larger table $rs$.

## Keeping the actual boundary and lower bounds

A pointwise maximum preserves (1): use a maximizing component at the central entry, then enlarging predecessor entries can only help. On positive caps $rs$ satisfies (1). For $j<r$, Bernoulli's inequality gives $((r-j)/r)^{1/j}\ge(r-j)/(r-j+1)$, so the first term is at least $1-1/r$, also its value for $j=r$. The sum of the two resulting bounds is at least $1-1/(rs)$ because $(r-1)(s-1)\ge0$. The genuine order is at least $rs$ by taking $s$ disjoint red cliques of size $r$ with cross edges blue.

Two more operations preserve (1) on positive central entries.

* Clip a coordinate by replacing $r$ with $R=\min(r,a)$ for $a\ge1$. Its effective decrement is $j'=R-\min(r-j,a)$. If $j'=0$ the first term is one. Otherwise $j'\le j$ and $(j'-1)/R\le(j-1)/r$. Since the ratio lies in $[0,1]$, both changes increase the term. The same argument clips the other coordinate.
* For a positive integer $C$, replace $N$ by $H=\lceil N/C\rceil$. Each decrement term increases relative to $\tau$ times its old value, with $\tau=N/(CH)$. Integrality gives $N-1\ge C(H-1)$, so $\tau(1-1/N)\ge1-1/H$.

Include the two genuine tables clipped only at $r=w$ and $s=w$, respectively. Also include the pointwise maximum of the genuine tables clipped at $(a,b)$ and damped by $C=4^{\min(a,b)}$, over all positive $a,b$. On positive caps the latter maximum is precisely
$$
 \max_{1\le a\le r,\ 1\le b\le s}\left\lceil N(a,b)/4^{\min(a,b)}\right\rceil.
$$
Indeed one can reduce the clipping levels to $r,s$ without decreasing the value. Every such component is bounded by $N$. On the diagonal the strip terms are polynomial in $k$ by the binomial upper bound $N(a,b)+1\le B(a,b)$. The damped maximum there is at most $1+(4/3)^{k+1}$, using $\sum_{a\ge0}\binom{k+a}{a}4^{-a}=(4/3)^{k+1}$.

Include the following two lower bounds as well.

**Biased first moment.** For $0<p<1$ put $H_p=\min(p^{-r/2},(1-p)^{-s/2})$. At $r,s\ge2$ use $\max(rs,\lceil\max_p H_p\rceil)$ as the component. A maximizer exists at the crossing of the two continuous branches. For each $p$, a coloring of $m=\lceil H_p\rceil$ vertices with independent red probability $p$ has expected total forbidden clique count at most
$$
 (1+1/H_p)\left(\frac1{(r+1)!}+\frac1{(s+1)!}\right)<1 .
$$
Here every falling factor after the first is at most $H_p$ and $H_p^{r+1}p^{\binom{r+1}{2}}\le1$, with the analogous inequality for blue. This proves $\lceil H_p\rceil\le N$. On the first positive row with $s\ge2$, either $p\ge1/s^2$ or $(1-p)^s\ge(1-1/s^2)^s\ge1-1/s$; in both cases $H_p\le s$. Use $rs$ on the first positive rows, including $(1,1)$ where adding one gives the usual first-moment lower bound for the Ramsey number.

Check a central point where $\lceil H_p\rceil>rs$ for its maximizing $p$ and $r,s\ge2$. For $j<r$ its real predecessor ratio is at least $p^{j/2}$. After taking the root and rounding, the first term is at least $\tau\sqrt p$ for $\tau=H_p/\lceil H_p\rceil$. Similarly the second term is at least $\tau\sqrt{1-p}$ when $l<s$. These suffice since $\sqrt p+\sqrt{1-p}\ge1$. If $j=r$, then $p^r<(rs)^{-2}\le(1-1/r^2)^r$ by Bernoulli, hence $\sqrt{1-p}\ge1/r$. The exhausted term $1-1/r$ plus the remaining term is at least $\tau$. The argument is symmetric when only $l=s$; if both are exhausted the terms already sum to at least one. The first positive rows dominate the required positive predecessor values. On the diagonal $\max_p H_p=2^{k/2}$.

**Bradač's estimate.** For $1\le r\le s$ include $\lceil H\rceil$ where $H=(s+1)2^{r-r^2/(2s)}/(8e)$, extended by symmetry. The ordered-word first moment constructs an avoider on every integer number of vertices strictly below $(s+1)2^{r-r(r-1)/(2(s+1))}/(8e)$. Its derivation from the label count is given in the earlier note. If $H>rs$ and $r\ge2$, the ratio of that bound to $H$ is $2^\Delta$, where $\Delta=r(r+s)/(2s(s+1))\ge r/(2s)$. The surplus $H(2^\Delta-1)$ exceeds $(\ln2)r^2/2>1$. Therefore the construction reaches $\lceil H\rceil$ vertices. When $H\le rs$, the grid already suffices. For $r=1$, $H\le(s+1)/(4e)\le s$. Thus this component is bounded by $N$ at every point. [Finite ordered-word estimate](COMPARISON_TABLE.md#bradačs-fixed-aspect-bound) · [Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

Increasing either positive coordinate multiplies $H$ by at most two. In the short coordinate the exponent increases by at most one, with the prefactor fixed. In the strictly longer coordinate the exponent increases by at most $1/2$ and the prefactor ratio is $(s+1)/s$, so the product is below two for $s\ge3$; at $(1,2)$ the product is $(3/2)2^{1/4}<2$. At a tie use the short-coordinate calculation for a decrement. Thus before rounding any interior $j$-step ratio is at least $2^{-j}$. Each term of (1) is at least $(H/\lceil H\rceil)/2$, including an exhausted decrement at caps at least two. On the diagonal this component is $O(k2^{k/2})$.

Take $X$ to be the maximum of the components just constructed. They are all nondecreasing. In the specified strip the oscillatory component is at most one, and the others are bounded by $N$, so $X=N$ there. Outside the strip, all components except $Y$ are still bounded by $N$. Since $Y\le\lceil3^{\min(r,s)}\rceil$, every affine bound in the theorem covers $Y+1$ as well: its unrounded right side is at least $3^{1+\min(r,s)}$. The auxiliary diagonal components have normalized log at most $\ln\sqrt2+o(1)$, uniformly for large $k$. As the oscillatory component's normalized log is at least $\ln\sqrt2-o(1)$, taking this maximum preserves its lower and upper limits and its fixed-factor stability.

## The sharper diagonal inequality

Let $B_j(x)$ now denote the piecewise linear interpolation of $d\mapsto\binom dj$ for integer $d\ge0$, which is convex and vanishes at zero. For all sufficiently large $r$, simultaneously for $1\le j\le r$, the constructed table also satisfies
$$
 X(r-j,r)\ \ge\ X(r,r)\,
 \frac{B_j\bigl((1-1/X(r,r))r/2\bigr)}{\binom rj}.                \tag{3}
$$
To see this for $Y$, let $D_0$ count the red points in a uniform $r$-subset of $2r$ points, exactly $r$ of which are red. Then $\mathbb E D_0=r/2$. Counting a chosen $j$-subset of the sample gives
$$
 \frac{B_j(r/2)}{\binom rj}\le\frac{\mathbb E\binom{D_0}j}{\binom rj}
 =\frac{(r)_j}{(2r)_j}=\frac{B(r-j,r)}{B(r,r)} .
$$
Here $(a)_j$ denotes the falling factorial. For $j<r$, $Y(r-j,r)$ is at least its unrounded central value times this last ratio. Since that central value is at least $Y(r,r)-1$, convexity at zero gives (3). For $j=r$ its right side is zero for $r\ge2$.

On sufficiently large diagonal entries the two strip terms, the damped term and the grid are all smaller than $Y$, since $4/3<\sqrt2$. For the biased first-moment winner at the diagonal take $p=1/2$, giving unrounded interior predecessor ratio at least $2^{-j/2}$. For the Bradač component it is at least $2^{-j}$. Both suffice: Jensen with $D_1\sim\operatorname{Bin}(r,1/2)$ gives $B_j(r/2)/\binom rj\le2^{-j}$. The same rounding and convexity argument proves (3) for either possible winner. This verifies the stronger top-clique sampling test in addition to (1). [Actual diagonal sampling inequality](WEIGHTED_SPINE_TRANSFER.md#a-direct-comparison-with-unequal-clique-thresholds)
