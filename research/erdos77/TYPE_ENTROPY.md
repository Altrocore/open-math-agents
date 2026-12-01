# Type entropy required for exponentially rare Ramsey avoidance

Let $n=\lfloor b^t\rfloor$ with $b>\sqrt2$, and put $g=\ln b-\frac12\ln2$. At each $t$, sample $n$ independent labels from a finite or countable type distribution $\pi(t)$. Given the labels, draw red–blue edges independently using the symmetric matrix of type-pair probabilities for that $t$. Write $A_t$ for the probability of avoiding a monochromatic $K_t$. All logarithms are natural.

Suppose $A_t\ge e^{-Kn}$ along an infinite subsequence for a finite constant $K\ge0$. For $Q_t=\lfloor e^{\gamma t}\rfloor$ with $0<\gamma<g$, let $q_t$ be the mass outside the $Q_t$ most probable types, using zero padding for finite support. Along that subsequence,
$$
\liminf q_t\ge e^{-K},\qquad
\liminf\frac{H(\pi(t))}{t}\ge e^{-K}g,
$$
where $H(\pi)=\sum_i\pi_i\ln(1/\pi_i)$, allowing $+\infty$.

Set
$$
L_t=\left\lceil \frac{t}{e}2^{t/2}
\exp\!\left(\frac{\tfrac32\ln t+\sqrt{\ln t}}{t}\right)\right\rceil
=(1+o(1))\frac{t}{e}2^{t/2}.
$$
The tail bound holds for every positive integer cutoff $Q_t=o(n/L_t)$. For a fixed $1-e^{-K}<\alpha\le1$, let $d_t(\alpha)$ be the fewest types carrying total mass at least $\alpha$, with $+\infty$ allowed. Along the subsequence,
$$
\liminf \frac{d_t(\alpha)L_t}{n}
\ \ge\ c(\alpha,K)
:=\sup_{\lambda>0}\frac{-K-\ln(1-\alpha+\alpha e^{-\lambda})}{\lambda}>0.
$$
For $\alpha=1$, $c(1,K)=1$, so the full support has size at least $(1-o(1))e n/(t2^{t/2})$. For $\alpha<1$, $c(\alpha,K)$ is the unique $r\in(0,\alpha]$ satisfying $D(r\Vert\alpha)=K$ on that interval, where
$D(r\Vert\alpha)=r\ln(r/\alpha)+(1-r)\ln((1-r)/(1-\alpha))$.

## Fair one-color bound at the block size

Write $L=L_t$, and let $\mu=\binom Lt2^{-\binom t2}$ be the expected number of red $K_t$ in the fair model. Stirling's formula gives $\mu/L\sim (e/\sqrt{2\pi})\exp(\sqrt{\ln t})$. Given two independent uniform $t$-sets, let $b_j$ be the probability their intersection has size $j$, multiplied by $2^{\binom j2}$. The overlap estimate uses the same split as the lower-tail proof in [NESTED_RAMSEY_WITNESSES.md](NESTED_RAMSEY_WITNESSES.md). For $2\le j\le t/2$,
$$
 b_j\le (t^2/L)^j 2^{\binom j2}.
$$
The ratio of this upper bound to its value at $j=2$ is $[(t^2/L)2^{(j+1)/2}]^{j-2}$, so the sum on this range is $O(t^4/L^2)$. For $j=t-i>t/2$ with $i\ge1$,
$$
 b_{t-i}
 = \mu^{-1}\binom ti\binom{L-t}i2^{-ti+i(i+1)/2}
 \le \mu^{-1}\bigl(tL\,2^{-3t/4+1/2}\bigr)^i.
$$
The base tends to zero, and $\mu t^4/L^2=o(1)$. Thus the ordered, off-diagonal sum of joint clique probabilities over pairs sharing an edge is $\mu^2\sum_{j=2}^{t-1}b_j=o(\mu)$. Janson's inequality bounds the probability of missing a red $K_t$ by $\exp[-(1-o(1))\mu]$. The probability of missing a blue $K_t$ is the same by symmetry.

## The type-mass bound

Condition on all sampled labels and let $X$ be the number in the top $Q_t$ types. Within each of those types, partition the vertices into disjoint blocks of size $L$ and a remainder of size at most $L-1$. Altogether at least $X-Q_t(L-1)$ vertices lie in full blocks. In each block, the more probable color has edge density at least $1/2$, so stochastic domination bounds its clique-miss probability by the fair one-color estimate. Set $\Lambda_t$ equal to minus the log of the fair one-color miss probability in a block of size $L$, divided by $L$. The block calculation gives $\Lambda_t\to\infty$. Internal edge sets of distinct blocks are conditionally independent. Thus the conditional avoidance probability is at most $\exp[-\lambda(X-Q_t(L-1))]$ for $0<\lambda\le\Lambda_t$. Taking the binomial expectation gives
$$
A_t\le \exp[\lambda Q_t(L-1)]\,[q_t+(1-q_t)e^{-\lambda}]^n.
$$
For any fixed $\lambda>0$, $A_t\ge e^{-Kn}$ and $Q_t=o(n/L)$ imply
$$
\liminf q_t\ \ge\ \frac{e^{-K}-e^{-\lambda}}{1-e^{-\lambda}}.
$$
Let $\lambda\to\infty$. Every type outside the top $Q_t$ has mass at most $1/(Q_t+1)$, so $H(\pi(t))\ge q_t\ln(Q_t+1)$. Taking $Q_t=\lfloor e^{\gamma t}\rfloor$ and letting $\gamma\uparrow g$ proves the entropy estimate.

To bound $d_t(\alpha)$ when finite, apply the finite bound with $Q_t=d_t(\alpha)$. Since $q_t\le1-\alpha$, it yields
$$
\frac{d_t(\alpha)(L-1)}{n}\ \ge\
\frac{-K-\ln(1-\alpha+\alpha e^{-\lambda})}{\lambda}.
$$
Taking the liminf for each fixed $\lambda$ proves the quantitative support bound. The supremum is positive because $\lim_{\lambda\to\infty}\ln(1-\alpha+\alpha e^{-\lambda})=\ln(1-\alpha)<-K$ for $\alpha<1$. The identity with the lower root of $D(r\Vert\alpha)=K$ follows from the Bernoulli Chernoff formula $D(r\Vert\alpha)=\sup_{\lambda\ge0}[-\lambda r-\ln(1-\alpha+\alpha e^{-\lambda})]$ for $0\le r\le\alpha$. For $\alpha=1$ the ratio is $1-K/\lambda$.

## Scope

- Type entropy alone gives no lower bound on avoidance. Taking every edge probability to be $1/2$ gives the fair coloring law even when the type entropy is arbitrarily large. That law has $A_t\le\exp(-c n^2/t)$ for fixed $b>\sqrt2$.
- At fixed $t,n$, existence of a typed model with $A_t\ge e^{-n}$ is equivalent to $R(t,t)>n$. Positive avoidance probability yields an avoiding finite coloring. Conversely, use the uniform distribution on the $n$ types of such a coloring and copy its colors between distinct types. Distinct sampled labels recover the coloring with probability $n!/n^n\ge e^{-n}$, using $\ln(n!)\ge\int_1^n\ln x\,dx$.

[VARYING_TYPE_SAMPLING.md](VARYING_TYPE_SAMPLING.md) gives clique thresholds for a fixed finite type matrix with varying type weights. The estimate here concerns concentration of type mass under an exponentially small avoidance probability and allows countably many types.
