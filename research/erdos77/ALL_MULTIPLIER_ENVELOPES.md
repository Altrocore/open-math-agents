# Exact envelopes for every integer multiplier

Let $F$ be a positive nondecreasing sequence with lower and upper exponential rates
$$
B_-=\liminf_{n\to\infty}F(n)^{1/n},\qquad
B_+=\limsup_{n\to\infty}F(n)^{1/n},\qquad 0<B_-\le B_+<\infty .
$$
For integers $m\ge2$ put
$$
T_m(n)=\left(\frac{n^{m-1}F(mn)}{m F(n)^m}\right)^{1/(m-1)}.
$$
Then
$$
\liminf_{n\to\infty}\sup_{m\ge2}T_m(n)
=\frac{1}{\displaystyle\limsup_{n\to\infty}F(n)/(nB_+^n)},\qquad
\limsup_{n\to\infty}\inf_{m\ge2}T_m(n)
=\frac{1}{\displaystyle\liminf_{n\to\infty}F(n)/(nB_-^n)}.
$$
Reciprocation interchanges zero and $+\infty$. These identities apply unconditionally to the diagonal Ramsey numbers $F(n)=R(n,n)$.

## Proof from extrema on tails

Write $v(n)=\log(F(n)/n)$ and $\ell_\pm=\log B_\pm$. For each fixed $n$, monotonicity of $F$ and comparison with the adjacent multiples of $n$ give
$$
\limsup_{m\to\infty}\frac{v(mn)}{mn}=\ell_+,\qquad
\liminf_{m\to\infty}\frac{v(mn)}{mn}=\ell_- .
$$
Indeed the two multiples bracketing an index $j$ differ by $n$, and their ratios to $j$ tend to one. The term $\log j/j$ tends to zero. Since $\log T_m(n)=[v(mn)-m v(n)]/(m-1)$, it follows that
$$
\limsup_{m\to\infty} T_m(n)=\frac{nB_+^n}{F(n)},\qquad
\liminf_{m\to\infty} T_m(n)=\frac{nB_-^n}{F(n)}.
$$
These bounds give the lower bound in the first identity and the upper bound in the second.

For the reverse bounds write $z_c(n)=\log(F(n)/(cn))/n$ for $c>0$. If $c<\limsup_n F(n)/(nB_+^n)$, then $z_c$ exceeds $\ell_+$ at arbitrarily late indices. Any tail containing such an index attains its maximum, since $\limsup z_c=\ell_+$. Hence there are arbitrarily large $n$ at which
$$
F(j)\le cj\left(\frac{F(n)}{cn}\right)^{j/n}\qquad(j\ge n).
$$
At each such index $T_m(n)\le1/c$ for every $m\ge2$. If $c>\liminf_n F(n)/(nB_-^n)$, the same argument using a tail minimum gives the reversed inequality for every $j\ge n$, and thus $T_m(n)\ge1/c$ for every $m\ge2$. Taking $c$ to the corresponding endpoint proves both identities for positive finite prefactors. If the upper prefactor is $+\infty$, the upper argument allows every $c>0$. If the lower prefactor is zero, the lower argument does so. The bounds from fixed multiples already cover a zero upper prefactor and an infinite lower prefactor.

## Consequences for the Ramsey sequence

Erdős Problem #1029 asks whether $R(n,n)/(n(\sqrt2)^n)$ tends to infinity. If it fails, there is a bounded subsequence of these ratios, so Spencer's lower bound gives $B_-=\sqrt2$. In this case
$$
P_-=\liminf_n\frac{R(n,n)}{n(\sqrt2)^n}\in[\sqrt2/e,\infty).
$$
For every $c>P_-$, infinitely many indices $n$ meet all the lower bounds
$$
R(mn,mn)\ge \frac{m}{c^{m-1}}\frac{R(n,n)^m}{n^{m-1}}\qquad(m\ge2).
$$
The optimal limiting uniform coefficient in the normalization $T_m$ is $1/P_-$. More generally, under $B_-=\sqrt2$, the assertion of #1029 is equivalent to $\inf_{m\ge2}T_m(n)\to0$. [Erdős Problem #1029](https://www.erdosproblems.com/1029) · [Spencer's lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

Under $B_+=\sqrt2$, unboundedness of $R(n,n)/(n(\sqrt2)^n)$ is equivalent to the existence of a sequence $n_i\to\infty$ with $\sup_{m\ge2}T_m(n_i)\to0$.

## Comparing the two envelopes at the same index

Set $U(n)=\sup_{m\ge2}T_m(n)$ and $L(n)=\inf_{m\ge2}T_m(n)$. For each $n$ these are positive and finite by the bounds on exponential rates. The limits along multiples give
$$
\log\frac{U(n)}{L(n)}\ge n\log\frac{B_+}{B_-}.
$$
If $F(j)^{1/j}$ converges to $B$, put $u(j)=v(j)/j$. For all $m\ge2$,
$$
\frac{|\log T_m(n)|}{n}
=\frac{m}{m-1}|u(mn)-u(n)|
\le4\sup_{j\ge n}|u(j)-\log B|=o(1).
$$
Thus convergence of the roots is equivalent to $\log(U(n)/L(n))=o(n)$ along some increasing sequence of indices. When the roots converge, that bound holds along the whole sequence.

The related arithmetic-progression criterion has a Lean proof for the actual Ramsey sequence. For every $\epsilon>0$, it suffices to find one integer $k\ge1$ and an eventual bound $|\log R(mk,mk)/(mk)-L|<\epsilon$ for all large $m$. This condition is equivalent to convergence of the unrestricted roots to $e^L$. The interpolation error between consecutive multiples is bounded by $k\log(4)/n$. The envelope identities above have written proofs. [Formal arithmetic-progression criterion](RamseyMultiplierEnvelope.lean)

At the critical doubling coefficient, the order of the infimum over multipliers and the limit along a particular sequence of endpoints changes the answer by a factor of $(\sqrt2)^{7/15}$. [Proof at the borderline](BINARY_DOUBLING_THRESHOLD.md#why-the-weakest-multiplier-must-grow-at-the-borderline)
