# What the off-diagonal upper bounds determine about the diagonal

Write $M(r,s)=R(r+1,s+1)$ for nonnegative integer clique caps $r,s$. The present global affine bounds and the upper Pascal recurrence allow a comparison table with diagonal lower root $\sqrt2$ and upper root $e^{1.247217191407}$. The table also tracks the **actual** Ramsey numbers at diverging aspect ratios to within $o(\min(r,s))$ in the logarithm. The construction concerns numerical inequalities. Existence of colorings with the assigned orders would be an additional condition. [Current diagonal certificate](cd3/NESTED.md)

## The comparison theorem

Fix $\sqrt2\le L<U<4$, put $b=\log U$, and prescribe a finite boundary width $m\ge0$. There is a symmetric, coordinatewise nondecreasing positive integer table $T$ with the following properties.

1. $T=M$ on $\min(r,s)\le m$. In particular both axes have entry 1. For positive $r,s$,
   $$
   T(r,s)\le T(r-1,s)+T(r,s-1).
   $$
2. The lower and upper limits of $T(n,n)^{1/n}$ are $L,U$. Also $T(n,n)\gg n^3 L^n$. For every fixed $\lambda>0$, replacing $n$ by $\lfloor\lambda n\rfloor$ changes $n^{-1}\log T(n,n)$, with the corresponding normalization, by $o(1)$.
3. Every global source inequality $M(r,s)\le\lceil C e^{A(r+1)+B(s+1)}\rceil$ with $A,B\ge0$, $A+B\ge b$ and $C\ge1$ holds for $T$ with the **same** constant. More generally, every integer upper bound $V(r,s)$ for $M$ that also bounds $\lceil e^{b\min(r,s)}\rceil$ is an upper bound for $T$.
4. At all positive $r,s$ the table dominates the elementary independent-edge first-moment bound
   $$
   \left\lceil\max_{0<p<1}\min\{p^{-r/2},(1-p)^{-s/2}\}\right\rceil.
   $$
   It also dominates the finite ordered-polarity bound, uniformly in $1\le r\le s$,
   $$
   T(r,s)\ge\left\lceil\frac{s+1}{8e}\,2^{r-r^2/(2s)}\right\rceil .
   \tag{B}
   $$
   This includes Bradač’s exponential lower bound at every fixed aspect greater than one. Uniformly in $s\ge r\ge1$, it also satisfies $T(r,s)\ge e^{-2r}M(r,s)$ and $T(r,s)\ge M(r,(s-4r)_+)$. As $d=s/r\to\infty$,
   $$
   0\le\log M(r,s)-\log T(r,s)\le O\!\left(r\,d^{-1+o(1)}\right)=o(r).
   \tag{1}
   $$
   In particular $T/M\to1$ whenever $d\to\infty$ and $d\ge r^{1+\epsilon}$ for a fixed $\epsilon>0$.

A source theorem can instead supply an unspecified multiplicative constant, or a sublinear error in the exponent. Property 3 preserves that type of assertion. It supplies an exact finite comparison with any *given* valid integer upper bound satisfying its hypotheses.

## A table built from actual Ramsey entries

We use two elementary facts about the upper Pascal inequality. Taking ceilings preserves it. A pointwise maximum of subsolutions preserves it, as does the coordinatewise increasing hull $P^\uparrow(r,s)=\max_{i\le r,j\le s}P(i,j)$. For the hull, a maximizing point different from $(r,s)$ belongs to a predecessor rectangle. A maximizer at $(r,s)$ satisfies the inequality there. These observations apply to nonnegative tables.

For each integer $i\ge0$ form
$$
D_i(r,s)=M(\min(r,i),(s-4i)_+).
$$
It is a monotone subsolution. When $r>i$ its first predecessor has the same value. When $s\le4i$ its value is 1. In the remaining interior cases the genuine Pascal inequality applies. Let $D$ be the maximum of all $D_i$ and their transposes. Each entry is an attained maximum since the terms with $4i\ge\max(r,s)$ have value 1. We have $D\le M$ and $D(r,s)\ge M(r,(s-4r)_+)$.

On the diagonal, the binomial Ramsey bound gives $D_i(n,n)\le\binom{n-3i}{i}$ when $4i\le n$, and 1 otherwise. The sum of these binomial coefficients counts compositions of $n$ with parts 1 and 4. Its initial values at $n=0,1,2,3$ are 1 and it satisfies $a_n=a_{n-1}+a_{n-4}$. Consequently $D(n,n)\le\rho^n$ for the root $\rho>1$ of $\rho^{-1}+\rho^{-4}=1$. Since $1/\sqrt2+1/4<1$, $\rho<\sqrt2$.

Include the two subsolutions $M(\min(r,m),s)$ and its transpose. They guarantee agreement on the prescribed strips and contribute only $O_m((1+n)^m)$ on the diagonal. Also include the increasing hull of
$$
E(r,s)=\left\lceil M(r,s)e^{-2\min(r,s)}\right\rceil.
$$
The multiplier is nonincreasing in either coordinate, so the upper Pascal inequality survives multiplication and rounding. This hull is bounded by $M$. Its diagonal entries are at most
$$
1+\sum_{j=0}^{\infty}\binom{n+j}{j}e^{-2j}
=1+(1-e^{-2})^{-(n+1)}.
$$
Here $j$ is the smaller coordinate of a point in $[0,n]^2$ and the other coordinate is at most $n$. Since $(1-e^{-2})^{-1}<\sqrt2$, this additional comparison does not raise the diagonal lower root.

For the biased random lower bound, put $H_p(r,s)=\min\{p^{-r/2},(1-p)^{-s/2}\}$. Its two predecessors are at least $\sqrt p\,H_p$ and $\sqrt{1-p}\,H_p$, respectively, so the upper Pascal inequality holds. Take $H=\lceil\sup_p H_p\rceil$. This table is also bounded by $M$. Indeed, in a random coloring on $N=\lfloor H_p\rfloor$ vertices with red probability $p$, the expected numbers of red $K_{r+1}$ and blue $K_{s+1}$ sum to at most $1/(r+1)!+1/(s+1)!<1$ for $r,s\ge1$ other than $r=s=1$. The exceptional case has $H(1,1)=M(1,1)=2$. The axes have $H=1$. On the diagonal $H(n,n)=\lceil 2^{n/2}\rceil$. This verifies the displayed first-moment bound for every edge bias and both clique sizes.

### Bradač’s fixed-aspect bound

Define $B(r,s)=r-r^2/(2s)$ for $1\le r\le s$ and extend by symmetry. We first prove (B) for $M$ uniformly, so no fixed-aspect threshold is needed. On each of $N$ ordered vertices independently sample a uniform label $(v,f)$ with $v\in\mathbb F_2^r$ and $f$ a linear functional satisfying $f(v)=1$. There are $(2^r-1)2^{r-1}\ge2^{2r-2}$ labels. For $i<j$ color $ij$ red if $f_j(v_i)=0$. In a red clique the evaluation matrix has diagonal entries 1 and is triangular, so its size is at most $r$.

For $k=s+1$, a blue $k$-set in increasing vertex order requires a word with $f_j(v_i)=1$ at all $i<j$. If the preceding vectors span a space of dimension $d$, a step preserving that dimension has at most $2^d 2^{r-d}=2^r$ label choices. A step increasing it has at most $2^r 2^{r-d-1}$ choices, since the specified values prescribe the functional on a space of dimension $d+1$. Inconsistent prescriptions give zero choices. There are at most $2^k$ patterns of dimension increases. Each extra exponent $r-d-1$ is used at most once, giving at most $2^{(r+1)k+\binom r2}$ blue words in total.

The expectation of the number of blue $k$-sets is at most
$$
\binom Nk\,2^{(r+1)k+\binom r2-(2r-2)k}.
$$
Use $\binom Nk\le N^k/k!$ and $(k!)^{1/k}\ge k/e$. For every integer $N<(k/e)2^{r-3-\binom r2/k}$ this expectation is less than one. Since $\binom r2/(s+1)\le r^2/(2s)$, the resulting genuine Ramsey lower bound implies (B) with $M$ on the left. The ordered graph and prefix count are the ingredients of Bradač’s construction. [Bradač, Section 3 and proof of Theorem 1.4](https://arxiv.org/html/2605.28793v3#S3)

Now set $Q(r,s)=\lceil (s+1)2^{B(r,s)}/(8e)\rceil$ for $1\le r\le s$, extend by symmetry, and put $Q=1$ on the axes. It is monotone and bounded by $M$. To verify Pascal, the partial derivatives of $B$ in its short and long coordinates are $1-r/s$ and $r^2/(2s^2)$. Thus either predecessor costs at most 1 in the exponent and the long-coordinate predecessor costs at most $1/2$. At $r=s$ both decrements are exactly $1/(2s)$. For $s\ge5$ and $r\ge2$, the unrounded predecessor sum divided by the parent is at least
$$
\frac{s}{s+1}(2^{-1}+2^{-1/2})\ge\frac56(2^{-1}+2^{-1/2})>1 .
$$
For $s\le4$ all entries of $Q$ are 1 since $B(r,s)\le s/2$. On the first positive row, the unrounded quantity $(x+1)2^{1-1/(2x)}/(8e)$ has derivative at most $2(1+\log 2)/(8e)<1$ for $x\ge1$. Its ceiling increases by at most 1 per step, exactly the contribution available from the axis. This proves Pascal everywhere.

Because each unit coordinate increment changes $B$ by at most 1, $B(r+1,s+1)\le B(r,s)+2$. Once $s+1\ge32e$, (B) implies even the unrounded $2^{B(r+1,s+1)}$ lower bound in the original clique-size variables. On the diagonal $Q(n,n)=O(n2^{n/2})$.

Denote by $P$ the maximum of $D$, the two strip tables, $E^\uparrow$, $H$, and $Q$. It is a monotone integer subsolution bounded by $M$, with $P(n,n)=O_m((1+n)(\sqrt2)^n)$.

## A Pascal subsolution supported near the diagonal

Write $a=\log L$. Choose $h$ with $b<h<\log4$. There is an increasing differentiable $f\colon[0,\infty)\to[0,\infty)$ satisfying $0<f'\le h$, $f(x)\le bx$ and
$$
f(x)=ax+3\log(1+x/C)+v(x)\big[(b-a)x-3\log(1+x/C)\big],
\qquad v(x)=\tfrac12\big[1+\sin(\log\log(C+x))\big].
$$
Take $C$ sufficiently large. The bracket is nonnegative by $3/C\le b-a$. The derivative is between $a$ and $b+3/C$ apart from the term $v'$ times the bracket, whose absolute value is at most $(b-a)/(2\log C)$. The phase is unbounded and its changes between consecutive integers tend to zero. Thus $f(n)/n$ has lower and upper limits $a,b$. Multiplying $n$ by a fixed positive constant changes the phase by $o(1)$.

Take an integer $w$ large enough that $2e^{-h/2}\cos\theta\ge1$ for $\theta=\pi/(2w+2)$. Put $c=e^{-b(w/2+m)}$ and set
$$
J(r,s)=
\begin{cases}
c\exp(f((r+s)/2))\cos(\theta(r-s)),& |r-s|\le w,\\
0,& |r-s|>w .
\end{cases}
$$
In its support the two predecessors sum to at least $2e^{-h/2}\cos\theta\,J(r,s)$, using the cosine addition identity and $f'\le h$. At a support endpoint the missing cosine is exactly zero. Outside the support the Pascal inequality is automatic. Since $(r+s)/2\le\min(r,s)+w/2$ on the support,
$$
J(r,s)\le e^{b(\min(r,s)-m)}.
$$
Its rounded increasing hull therefore has value at most 1 on the prescribed strips and at most $\lceil e^{b\min(r,s)}\rceil$ everywhere. Its diagonal value is exactly $\lceil c e^{f(n)}\rceil$ since $f$ increases and the cosine is at most 1.

Now take $T=\max(P,(\lceil J\rceil)^\uparrow)$. The preceding inequalities prove parts 1–3 and the finite assertions in part 4. In particular $e^{f(n)}\ge L^n(1+n/C)^3$. This polynomial factor makes the oscillating term dominate $P(n,n)$ even at $L=\sqrt2$. It also preserves Spencer’s diagonal lower bound with its linear prefactor for all sufficiently large indices. [Spencer’s diagonal lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

For (1), the genuine off-diagonal size estimate gives $\log M(r,s)=(1+o(1))r\log d$ uniformly as $d\to\infty$. Hence $\lceil e^{br}\rceil\le M(r,s)$ eventually, and $T\le M$ in this regime. The genuine consecutive-ratio bound gives $\log(M(r,j)/M(r,j-1))\le d^{-1+o(1)}$ uniformly over $s-4r<j\le s$, since $j/r=d+O(1)$. Sum over those $4r$ steps and use $T(r,s)\ge M(r,s-4r)$. If $d\ge r^{1+\epsilon}$ then $r d^{-1+o(1)}\to0$. [Uniform ratio bound and size asymptotic](OFF_DIAGONAL_SMOOTHNESS.md) · [Bradač, off-diagonal lower bounds](https://arxiv.org/html/2605.28793v3)

## Applying the full amended CD3 data

For the amended bank put $Z=1.247217191407$, the exponent of its final diagonal profile. Exact rational minima of $A+B$ in the source arrays are as follows. The intercept and slope use the original clique sizes, so their upper bounds have exponent $A(r+1)+B(s+1)$ in this note.

| Input | Number of lines | Minimum $A+B$ |
| --- | ---: | ---: |
| ZBS grounded lines | 1,128 | 1.323966636340662003036053 |
| ZBS source pairs | 2,713 | 1.255840426187 |
| Original CD3 source pairs | 7,574 | 1.250901686966 |
| Appended source pairs | 9 | 1.366430504844 |

One of the stock sources also improves the finite comparison in part 4 to $T(r,s)\ge M(r,(s-3r)_+)$ for $r\le s$. In the construction use delay $3i$ in place of $4i$. Source 4850 (zero-based CD3 index) has $A=1.034798713213$, $B=0.340972471475$. Each nonconstant contribution on the diagonal is $M(i,n-3i)$, where $0\le i\le n/3$. Its logarithm is at most
$$
O(1)+Ai+B(n-3i)\le O(1)+n\max(A/3,B)<O(1)+0.345n.
$$
Since $0.345<\log\sqrt2$, the delayed term still fits the diagonal estimates. This use of a source depends on its Ramsey conclusion with its multiplicative constant. The four-step construction above needs only the classical binomial bound.

All four minima exceed $Z$. The same comparison applies to unconditional estimates assembled from the stored profiles at other aspect ratios. For **each** stored raw or combined profile $Q$ with density threshold $p_Q\le1/2$,
$$
L_Q(t)\ge Z\min(1,t)\qquad(t\in I_Q).                              \tag{2}
$$
In a complementary pair at least one of its two thresholds is at most $1/2$. Apply (2) in its orientation. The identity $t\min(1,1/t)=\min(1,t)$ shows that the resulting unconditional exponent is at least $Z\min(k,\ell)$ for clique sizes $k,\ell$. Thus part 3, with $U=e^Z$, preserves the scalar upper bound from every such pair as well as from every source. This uses the ordinary unconditional conclusions of the bank. Its density-dependent assertions about specific graphs require host and subgraph data that the table does not encode. [Theorem 5.7 and source claims](https://github.com/arhancanli/quantavane-diagonal-ramsey/blob/1ea3344a24d995520927784329e0706eb1514bf9/papers/diagonal-ramsey-2026/unconditional/P3_BANKS.md)

To reproduce (2), use the pinned ZBS tables, stock CD3 bank, and local appended certificate listed in the replay instructions. Collect their raw and closed shapes $(p,x_i,y_i)$, including the 320 earlier auxiliaries and the 507 in the extension, the constant direct root and its combined root. For each shape with $p\le1/2$, inspect every knot and $t=1$ if it belongs to the domain. Take the minimum of $L_Q(t)/\min(1,t)$ at those points using rational arithmetic. On a segment above 1 the expression is affine; below 1 it has the form $c/t+d$ and is monotone or constant. The minimum across all eligible shapes is exactly $1247217191407/1000000000000=Z$, attained at the new root. For the source table above, take the minimum of the exact rational sums in each array. [Pinned inputs and replay commands](cd3/NESTED.md#replay) · [Exact projection check](cd3/verify_nested.py)

Every finite deduction that alternates those upper bounds with the upper Pascal recurrence and coordinatewise monotonicity remains valid for $T$, including stopping a recurrence on an arbitrary lattice boundary. Consequently even the pair of diagonal endpoints $\sqrt2,e^Z$ is compatible with these scalar estimates and (1). The earlier comparison based on a power of a binomial table addressed mixed-clique and dependent-random-choice tests at bounded aspect ratios. The construction here addresses the full affine sources, the stored unconditional profile estimates, and quantitative agreement with genuine Ramsey entries far from the diagonal. A proof for Erdős #77 still needs a condition that rules out these numerical oscillations for realizable colorings.

The comparison also respects the new fixed-factor subsequence bounds. If $T(n_i,n_i)^{1/n_i}\to\sqrt2$, property 2 gives the same limit at $\lfloor t n_i\rfloor$ for each fixed $t\ge1$. The convergence is uniform for $t$ in each compact interval $[1,m]$. Indeed, subdivide the interval by a finite geometric mesh of ratio at most $1+\epsilon$. Monotonicity bounds an intervening logarithm by its value at the upper mesh point, and changing the normalization from the lower to the upper point costs a factor at most $1+\epsilon+o(1)$. Let $\epsilon$ decrease to zero. Consequently the particular table stays near the lower endpoint on those windows even though it reaches the upper endpoint along other subsequences. [Cross-scale bounds for actual Ramsey colorings](cd3/NESTED.md)

## A prescribed range of index factors growing without bound

Let $\Lambda(n)\ge1$ be any given finite nondecreasing function on the positive integers, with $\Lambda(n)\to\infty$. One can choose the table above so its diagonal exponents $a_n=\log T(n,n)/n$ obey
$$
                 \sup_{n\le m\le n\Lambda(n)}|a_m-a_n|\longrightarrow0
$$
and still have lower and upper limits $\log L$ and $\log U$. The choice of table depends on $\Lambda$.

In the construction of $f$, replace $\log\log(C+x)$ by a phase $\phi(x)$. Choose integer knots $X_j$ starting at a sufficiently large index $j=J$, with $X_{j+1}>\max(e X_j,X_j\Lambda(X_j))$. Start the phase at zero, keep it constant below $X_J$, and increase it by $1/j$ on $[X_j,X_{j+1}]$. Interpolate in the normalized logarithmic coordinate $u=\log(x/X_j)/\log(X_{j+1}/X_j)$ using $3u^2-2u^3$. The phase and derivative match at both ends, and $x|\phi'(x)|\le 3/(2j)$. Choosing $J$ large keeps the term $v'$ times the bracket in the proof of the Pascal inequality as small as required. The phase tends to infinity, with vanishing increments on the integers, so both endpoint values are still attained in the limit.

For $X_j\le n<X_{j+1}$, monotonicity gives $n\Lambda(n)\le X_{j+1}\Lambda(X_{j+1})<X_{j+2}$. The phase changes by at most $1/j+1/(j+1)$ throughout this entire window. The polynomial term in $f(x)/x$ is uniformly $o(1)$ for $x\ge n$, as is the effect of rounding on the diagonal. These observations prove the displayed bound. Thus even a growing range of local comparisons, with errors tending to zero, can coexist with oscillation for tables satisfying the estimates in the comparison theorem.

## An oscillation excluded by extremal colorings

For $U>2$, the particular table constructed from $P$ and the width-$w$ function $J$ fails a necessary inequality for true Ramsey numbers. This holds for both the original phase and the phase adapted to $\Lambda$. Choose integers $t$ tending to infinity at which $v(t)\to1$, and put $j=\lfloor\sqrt{t}\rfloor$. Both phases satisfy $xv'(x)\to0$. Hence $v(x)\to1$ and $f'(x)\to\log U$ uniformly on $[t-j,t]$ along these integers.

In the predecessor rectangle $[0,t-j]\times[0,t]$, every point of the support of $J$ has mean coordinate at most $t-j+w/2$. By monotonicity of $f$ and $P$ this gives
$$
 T(t-j,t)\le \max\{P(t,t),\lceil c\exp f(t-j+w/2)\rceil\}.
$$
Here $P(t,t)=O_m((1+t)(\sqrt2)^t)$, whereas $T(t,t)=\lceil c\exp f(t)\rceil$ and $f(t)/t\to\log U$. The first term is exponentially negligible. Integrating the derivative on the remaining interval, and absorbing the fixed width and rounding, gives
$$
 \limsup\left(\frac{T(t-j,t)-1}{T(t,t)-1}\right)^{1/j}\le\frac1U.
$$
For actual Ramsey numbers, taking $k=t+1$ in the one-color clique comparison gives a lower limit at least $1/2$ for the same ratio. Thus the table fails this comparison whenever $U>2$, even if its diagonal exponent changes arbitrarily slowly on the prescribed windows. In particular the table with $L=\sqrt2$ and $U=e^{1.247217191407}$ cannot realize all the orders of genuine colorings. This argument leaves open which other oscillations are compatible with the Ramsey orders. [Proof for genuine extremal colorings, inequalities (5) and (6)](WEIGHTED_SPINE_TRANSFER.md#a-direct-comparison-with-unequal-clique-thresholds)
