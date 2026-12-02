# A doubling alternative for diagonal Ramsey numbers

Write $R(n)$ for the diagonal Ramsey number, $B=\sqrt2$, $c=\sqrt2/e$, $u_n=\log R(n)/n$, and
$$
K=\liminf_{n\to\infty}\frac{nR(2n)}{R(n)^2},\qquad
K_0=e\,2^{43/60},\qquad K_*=e\,2^{11/15}.
$$
The two constants are approximately $4.46717$ and $4.51908$. The following statements concern the unrestricted Ramsey numbers.

1. Either $\liminf R(n)^{1/n}>\sqrt2$ or $K\le K_*$. Thus an eventual doubling estimate with any coefficient strictly larger than $K_*$ would improve the classical exponential lower rate.
2. Suppose $\liminf R(n)^{1/n}=B$ and $K>K_0$. For every sequence whose roots approach $B$, multiplying **or** dividing its indices by $3$ or $5$ puts all four resulting root sequences a fixed distance above $B$ eventually. Round divided indices down. The gap can be chosen uniformly over such sequences. The limiting profile as a function of $\log_2 n$ also rises at least linearly away from each of its minima.
3. Suppose $\liminf R(n)^{1/n}=B$ and $K=K_*$. There are integers $m_j\to\infty$ satisfying $m_{j+1}=16m_j+7$ such that, for every fixed integer $h\ge0$,
$$
\frac{R(m_j-h)}{(m_j-h)B^{m_j-h}}\longrightarrow c B^h .
$$
In particular the prefactor $R(n)/(nB^n)$ has lower limit $c$ and infinite upper limit. Along these endpoints $R(m_j-h)/R(m_j)\to1$ for every fixed $h$. There are also intervals of unbounded length with endpoint ratio tending to one, by a diagonal choice of $h$.

Spencer's lower bound $R(n)\ge(c-o(1))nB^n$ and the binomial Ramsey upper bound are the external estimates used in the proof. The coefficient $K$ is unknown. These implications do not establish either convergence or the value in the prize question. [Spencer](https://doi.org/10.1016/0097-3165(75)90071-0) · [Erdős #77](https://lefttosolve.com/p/Erdos77.erdos_77)

## An elementary adjacent bound

Eventually $R(k)/R(k-1)<64$. To see this, suppose the inequality fails along an infinite sequence. In an extremal coloring on $N=R(k)-1$ vertices, take a monochromatic neighborhood $X$ of size $x\ge(N-1)/2$ and call its color red. Each vertex in $X$ has at most $R(k-1)-1\le (N-63)/64<x/32$ blue neighbors inside $X$. Indeed its blue neighborhood inside $X$ avoids a blue and a red $K_{k-1}$, by extending to the vertex itself or to the center of $X$.

Let $T$ be a largest red clique in $X$. Summing the blue degrees into $X$ from $T$ shows that the average number of blue neighbors in $T$ of a vertex of $X$ is at most $k/32$. At least $x/8$ vertices have at most $s=\lfloor k/28\rfloor$ such neighbors. Omit $T$ and group the remaining vertices by their exact blue neighbors $Y\subseteq T$. Each group has no red clique of size $|Y|+1$, since adjoining $T\setminus Y$ would enlarge $T$. It also has no blue $K_k$. Thus
$$
x/8-k\le\left(\sum_{a\le s}\binom{k}{a}\right)\binom{k+s}{s}
\le (s+1)\binom{k}{s}\binom{k+s}{s}.
$$
The sum starts at zero. The last expression is at most $2^{(13/28+o(1))k}$ by $\binom{n}{s}\le(en/s)^s$ and $28\cdot29e^2<2^{13}$. But $x\ge 2^{(1/2-o(1))k}$, a contradiction.

## The limiting profile under positive doubling

The rest of the proof assumes $K>0$. For any fixed $0<C<K$ define $H_C(n)=CR(n)/(2n)$. Eventually $H_C(2n)\ge H_C(n)^2$. Linearly interpolate $f(n)=\log R(n)$ on the positive reals. It is eventually Lipschitz with constant $\log64$. On $[1,2]$ the profiles $2^{-j} f(2^j x)$ are uniformly bounded and eventually have this common Lipschitz constant. At dyadic rational $x$ they converge, since $2^{-j}\log H_C(2^j x)$ is eventually nondecreasing at integer arguments and differs from the profile by $o(1)$. Using a finite dyadic net proves uniform convergence to a continuous function $P(x)$ with $P(2)=2P(1)$.

Consequently $u_n=Q(\log_2 n\bmod1)+o(1)$, where $Q(z)=P(2^z)/2^z$ is continuous on the circle. Every phase is approached by integer indices, so the minimum of $Q$ equals $\liminf u_n$. Assume this minimum is $b=\log B$, and let $x\in[1,2)$ satisfy $P(x)=bx$. We call $x$ a minimizing mantissa.

Write $D=64$ and $v=\log(D/B)=11b$. For a large integer $l$ put $C_l=\inf_{r\ge l}rR(2r)/R(r)^2$. For all $r\ge l$, $H_{C_l}(2r)\ge H_{C_l}(r)^2$. For any integer $j$ and $y=2^j x$ this yields the supporting inequality
$$
\log H_{C_l}(l)\le by+(l-y)_+\log D. \tag{1}
$$
Indeed iterate from $l$ to $2^a l$, compare $f(2^a l)$ to $f(2^a y)$ by monotonicity and the adjacent bound, then divide by $2^a$ and let $a\to\infty$. The logarithmic normalization in $H_{C_l}$ vanishes after division. The limit from $y$ is $2^jP(x)=by$.

Take $l=\lfloor y\rfloor$ and $l=\lfloor y\rfloor+1$. For every fixed $C<K$, Spencer's bound and (1) imply
$$
g(\{2^j x\})\ge \log(Cc/2)-o_j(1),
\qquad g(z)=\min\{bz,v(1-z)\}. \tag{2}
$$
The error is uniform over minimizing mantissas, since both integers are at least $2^j$ and the lower bound on $R(l)/(l B^l)$ is eventual and uniform. The same arguments work with $C_l$ at the individual integer in (1).

## The four phases

If $K>K_0$, choose $C<K$ with $\log(Cc/2)>(13/30)b$. Equation (2) puts $z_j=\{2^jx\}$, for every sufficiently large $j$, in
$$
13/30<z_j\le1-13/330.
$$
Its binary digits cannot contain `1111`. At such a start the value would exceed $(15+13/30)/16$, above this interval. Without four consecutive ones every suffix is at most $14/15=0.\overline{1110}_2$, by grouping its digits in blocks of four. A suffix beginning with zero is thus at most $7/15$. At a zero followed by at most two ones and another zero the initial suffix would be at most $(3+7/15)/8=13/30$. Hence successive zeros have exactly three ones between them, giving precisely the four phases $7/15,14/15,13/15,11/15$. The [Lean lemmas](BinaryRamseyPhase.lean) formalize this orbit argument.

Every minimizing mantissa therefore reaches $7/15$ modulo one at infinitely many dyadic dilations. Substitution in (2) gives $\log(Cc/2)\le7b/15$ for all $C<K$, hence $K\le(2/c)B^{7/15}=K_*$. For $K\le K_0$ the same upper bound is automatic. This proves assertion 1.

The uniform cutoff in (2) places all minimizing mantissas in a finite set of rationals whose reduced denominators have odd part exactly $15$. Multiplying or dividing by a power of two to normalize to $[1,2)$ leaves this odd part invariant. Multiplication by $3$ or $5$ replaces $15$ by $5$ or $3$, and division replaces it by $45$ or $75$. None of the four images minimizes $Q$. Continuity of $Q$, finiteness of the minimizing set and invariance of the phase under normalization give a positive uniform gap at all four images. Rounding the divided indices changes the logarithmic phase by $o(1)$. This proves assertion 2. It also implies an exponential loss in $n^2 R(3n)/R(n)^3$ when the output indices approach the minimum and an exponential gain when the input indices do. The same conclusion holds for the corresponding fifth-power ratio.

More generally, let $M$ be the finite set of minimizing mantissas. Any positive integer $q$ carrying a minimizing mantissa $x$ to another after normalization satisfies $qx=2^d x'$ for some $x'\in M$. Each ordered pair in $M$ permits at most one odd part of $q$. It also requires $q\bmod 15\in\{1,2,4,8\}$. Indeed take arbitrarily large $j$ with $\{2^jx\}=7/15$. Then $\{2^jqx\}$ must belong to the four phases, forcing $7q\bmod15\in\{7,14,13,11\}$. For each fixed $q$ excluded by either test, multiplying or dividing low-root indices by $q$ produces a positive gap above $B$. The gap may depend on $q$.

To quantify the rise near a minimum, let $S$ be the four phases in the digit argument. Choose $a$ and $C<K$ with $(13/30)b<a<\log(Cc/2)$. For any $x\in[1,2]$, the proof of (1) with $2^jP(x)$ in place of $by$, followed by the two neighboring integer comparisons, gives
$$
2^j(P(x)-bx)\ge\log(Cc/2)-g(\{2^j x\})-o_j(1)
$$
uniformly in $x$. Any point whose entire doubling orbit has $g\ge a$ belongs to $S$, by the four-phase proof. On the compact set of circle points whose distance from $S$ lies in $[1/120,1/60]$, a uniform finite number $H$ of doublings suffices to reach $g<a$. Indeed the open sets on which one of the first $H$ iterates satisfies this strict inequality increase to cover that compact set.

Fix a minimizing mantissa $x_0$. For $x$ sufficiently close to $x_0$ with $x\ne x_0$, take $j$ so that $2^j|x-x_0|\in[1/120,1/60]$. As $j$ is large, $\{2^j x_0\}\in S$. The minimum circle separation in $S$ is $1/15$, so the distance of $\{2^j x\}$ from $S$ is exactly $2^j|x-x_0|$. Apply the last display at $j+h$, for some $h\le H$ with $g(\{2^{j+h}x\})<a$. This gives $P(x)-bx\ge \kappa |x-x_0|$ for a fixed $\kappa>0$. The profile is Lipschitz, and the minimizing set is finite and disjoint from $1,2$. Changing to the logarithmic coordinate therefore bounds $Q-b$ above and below by positive constant multiples of distance to its minimizing set on the circle. In particular $Q$ cannot be differentiable at a minimizing phase.

## The borderline and preceding Ramsey numbers

At $K=K_*$ take an increasing progression $j=j_0+4i$ with $2^jx=m_i+7/15$. Thus $m_{i+1}=16m_i+7$. Apply (1) at $l=m_i$. Spencer's lower bound and $C_{m_i}\to K_*$ match its upper bound to $o(1)$, since $\log(K_*c/2)=7b/15$. It follows that $R(m_i)/(m_i B^{m_i})\to c$.

Fix an integer $p\ge1$, put $s=16^p$, and write $d=7(s-1)/15$, so $m_{i+p}=s m_i+d$. Iterating the doubling inequality with $C_{m_i}$ gives
$$
\frac{R(s m_i)}{s m_i}\ge\frac{2}{C_{m_i}}
\left(\frac{C_{m_i}R(m_i)}{2m_i}\right)^s
=(1+o(1))c B^{s m_i+d}.
$$
The endpoint estimate for $m_{i+p}$ and $s m_i/m_{i+p}\to1$ show that $R(s m_i)/R(m_{i+p})\to1$. Monotonicity gives the same ratio for each of the intervening indices. Given $h$, choose $p$ with $d\ge h$ and apply this squeeze starting $p$ periods earlier. It now holds along the original sequence of endpoints for every fixed $h$, proving assertion 3.

## Why the weakest multiplier must grow at the borderline

Retain the hypotheses of assertion 3 and its sequence $m_i$, put $z=7/15$ and $y_i=m_i+z$. For fixed $q\ge2$, measure the transfer from $m$ to $qm$ by
$$
T_q(m)=\left(\frac{R(qm)/(qm)}{(R(m)/m)^q}\right)^{1/(q-1)}.
$$
There are exactly two possible limits along $m_i$. If the normalized mantissa of $qx$ minimizes the profile, then $T_q(m_i)\to K_*/2$. Otherwise $T_q(m_i)$ tends to infinity exponentially in $m_i$. In contrast, allowing $q$ to depend on $i$ gives
$$
\lim_{i\to\infty}\inf_{q\ge2}T_q(m_i)
=\frac1c
<\frac{K_*}{2}
=\inf_{q\ge2}\lim_{i\to\infty}T_q(m_i).
$$
Consequently any choices $q_i$ coming within $o(1)$ of the infimum must tend to infinity.

To prove the finite-limit case, normalize $qx$ to $x'\in M$. Then $Y_i=qy_i$ is on the dyadic ray through $x'$, with its exponent increasing by four at each step. Choose a fixed $r$ such that $Y_i/2^r$ has fractional part $z$ for large $i$ and $2^r z\ge qz$. One congruence class of $r$ modulo four gives this phase, so $r$ can be taken as large as needed. The earlier integer $l_i=\lfloor Y_i/2^r\rfloor$ satisfies the saturated endpoint estimate for $x'$. Iterating the doubling inequality $r$ times gives
$$
\frac{R(2^r l_i)}{2^r l_i}
\ge (2/K_*+o(1)) B^{Y_i}.
$$
Now $2^r l_i=Y_i-2^r z\le qm_i\le Y_i$, and $2^r l_i/(qm_i)\to1$. Monotonicity transfers this lower bound to $R(qm_i)/(qm_i)$, while (1) at $Y_i$ gives the matching upper bound. Substituting $R(m_i)/m_i\sim (2/K_*)B^{y_i}$ yields $T_q(m_i)\to K_*/2$. This includes $q=2$. If the image mantissa has profile value $b'>b$, uniform convergence to the profile instead gives $m_i^{-1}\log T_q(m_i)\to q(b'-b)/(q-1)>0$.

Finally write $a(n)=R(n)/(nB^n)$. Then $T_q(m_i)=[a(qm_i)/a(m_i)^q]^{1/(q-1)}$. By Spencer's bound $a(j)\ge c-o_i(1)$ uniformly for $j\ge m_i$, while $a(m_i)\to c$. This gives $T_q(m_i)\ge 1/c-o_i(1)$ uniformly for $q\ge2$. For each fixed $i$, the lower root limit along multiples of $m_i$ equals $B$ by monotonicity, so $\liminf_{q\to\infty}T_q(m_i)=1/a(m_i)$. This supplies the matching upper bound on the infimum. The strict gap is $K_*c/2=B^{7/15}>1$. [Proof of the general identities along multiples](ALL_MULTIPLIER_ENVELOPES.md)

### How large must the multiplier be?

There is a fixed $\delta>0$ such that
$$
\lim_i\min_{2\le q\le\delta m_i}T_q(m_i)=K_*/2 .
$$
In fact every near-minimizing multiplier has **odd part greater than $\delta m_i$** eventually. Conversely, given any $f(m)\to\infty$, some $q_i=O(m_i f(m_i))$ satisfy $T_{q_i}(m_i)\to1/c$. Thus the smallest achievable exponent in a schedule $q_i=m_i^{\gamma+o(1)}$ attaining the weaker transfer is exactly $\gamma=1$.

For the lower bound, write $m=m_i$, $y=m+z=2^j x$, and $G(n)=R(n)/n$. Choose four consecutive powers $s=2^h$ starting with the first one at least $100q$. They all lie in $[100q,1600q]$. Take $\delta$ small enough that $j-h$ exceeds the four-phase cutoff for every one of these choices whenever $q\le\delta m$. Multiplication by $q$ sends the four phases to a doubling orbit modulo $15$. Every such orbit meets $\{0,1,\ldots,7\}$ in its numerator: cycles are represented by $0,1,3,5,7$. Hence some choice gives $t=\{qy/s\}\le z$. Set $a=\lfloor qy/s\rfloor$, so $a\ge m/1600-1$. The lower bound at $a$ and dyadic iteration give, uniformly,
$$
\log G(sa)\ge b qy+s b(z-t)-s\epsilon_m-\log(K_*/2),
\qquad \epsilon_m\to0.
$$
Indeed $\log((C_a/2)G(a))\ge ba+bz-o(1)$ uniformly on this tail, and $C_a\le K_*$. If $t=z$, then $sa=qy-sz\le qm$. If $t<z$, then $s b(z-t)\ge100q b/15>qz\log64$. This absorbs the whole cost of moving from $sa$ down to $qm$ when $sa>qm$, by the adjacent bound. In either case $sa/(qm)=1+O(1/m)$ uniformly. As $s/(q-1)$ is bounded and $G(m)\sim(2/K_*) B^y$, substitution gives $\log T_q(m)\ge\log(K_*/2)-o(1)$ uniformly. The limit at $q=2$ supplies the upper bound on the minimum.

To see why the odd part also matters, write $q=sp$ where $s$ is a power of two and $p$ is odd. For $p\ge3$, iteration at $pm$ gives
$$
T_{sp}(m)\ge
(C_{pm}/2)^{(s-1)/(sp-1)}
T_p(m)^{s(p-1)/(sp-1)}
\ge \min\{C_{pm}/2,T_p(m)\}.
$$
For $p=1$ the direct bound is $T_s(m)\ge C_m/2$ when $s\ge2$. Because $K_*/2>1/c$, a near-minimizing $q_i$ must therefore have $T_{p_i}(m_i)\to1/c$, forcing $p_i>\delta m_i$ eventually.

For the converse choose $16^t\in[m f(m),16m f(m))$ and put $Y=16^t y$, $q=\lfloor Y/m\rfloor$. Then $0\le Y-qm<m$, and (1) at $Y$ gives $G(qm)\le (2/C_{qm})B^Y$. Substitution and $G(m)\sim c B^m$ yield $\log T_q(m)\le-\log c+O(m/q)+o(1)$. Here $m/q\to0$, and the earlier uniform lower bound proves the claim. Taking $f(m)=\log m$ realizes exponent one.

## Sharpness for numerical sequences

An explicit integer sequence attains the borderline while obeying the same prefactor, monotonicity and adjacent-ratio bounds. This shows where an improvement would need more structure from Ramsey colorings. Set $v_0=9b$, $x_0=7/15$, $w(s)=v_0\max(s,0)+b\max(-s,0)$ and
$$
h(s)=\inf_{j\in\mathbb Z}w(s-2^j x_0),\qquad
F_0(n)=(2/K_*)n B^n e^{h(n)}.
$$
We have $h(2s)=2h(s)$. The slopes of the translates of $w$, and hence the one-sided difference quotients of their infimum over positive lengths, lie between $-b$ and $v_0$. Thus $F_0$ is increasing, and $F_0(n+1)/F_0(n)\le32(1+1/n)$. Its doubling coefficient is exactly $K_*$ at every index. For $j\ge0$, the fractional part of $2^j x_0$ belongs to the four-cycle, so its cost to any integer is at least $7b/15$ (compare the floor and ceiling). The terms for $j<0$ exceed this bound at all large positive integers. Equality holds at the floors with fractional part $7/15$ for $j$ a large multiple of four. Consequently $F_0(n)\ge c n B^n$ eventually and its lower root rate is $B$. Also $h(s)\le bs$ by comparison with the next orbit point, so the upper root rate is at most two. Rounding up to integers preserves the lower rate, monotonicity, the eventual adjacent bound of $64$, and the limiting doubling coefficient.

The same example realizes near-minimizing multipliers of linear order. Its saturated endpoints are $m_i=(7/15)(16^i-1)$, and $q_i=16^i+1$ satisfies $q_i m_i=m_{2i}$. Consequently $T_{q_i}(m_i)\to1/c$ while $q_i/m_i\to 15/7$. This shows that a universal requirement $q_i/m_i\to\infty$ would need more information than the numerical hypotheses used here.

The strict inequality at $K_0$ in the four-phase conclusion also matters for this class. In the same construction replace $K_*$ by $K_0$ and take $x_0$ with a nonperiodic binary fractional part composed of blocks `0111` and isolated `011` blocks. Put successively $1,2,3,\ldots$ regular blocks between exceptional blocks. Every suffix has value at most $14/15$. Suffixes starting with a one have value at least $1/2$, and regular zero starts have value at least $7/16$. At the exceptional zero starts, the initial `011` is followed by increasingly long stretches of the regular period, so their suffix values tend to $(3+7/15)/8=13/30$. Therefore the lower limit of $\min\{b\{2^jx_0\},v_0(1-\{2^jx_0\})\}$ is exactly $13b/30$. The integer costs $h(n)$ are eventually at least $13b/30-o(1)$: large orbit indices give this bound at both neighboring integers, and bounded orbit points have diverging cost as $n\to\infty$. Taking floors at the exceptional zero starts attains the bound asymptotically. The sequence has the Spencer prefactor lower bound, the same adjacent-ratio bound, and an irrational minimizing mantissa (normalize $x_0$ by a power of two). This example concerns numerical sequences.

For estimates that may choose the multiplier as a function of the input, tail extrema provide simultaneous upper and lower comparisons for all integer multiples. [All-multiplier identities](ALL_MULTIPLIER_ENVELOPES.md)
