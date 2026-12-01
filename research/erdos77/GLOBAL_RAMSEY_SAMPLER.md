# Sampling a nearly uniform Ramsey avoider from independent edges

Give the edges of the labeled $K_m$ independent fair colors. While a monochromatic $t$-set exists, select one and replace all its $\binom t2$ edge colors by fresh independent fair colors. Return the coloring when the search finds none. Selecting the first violating set in lexicographic order specifies an implementation using only $m,t$ and random bits.

Let $Q$ be the output law and $U$ the uniform law on labeled colorings without a monochromatic $K_t$. For every $w_t\to\infty$ with $w_t=o(t)$, the sampler satisfies $\|Q-U\|_{\rm TV}=o(1)$ at
$$
m=\left\lfloor\frac{t}{e}\,2^{t/2}
\exp\!\left[-\frac{\frac32\log t+w_t}{t}\right]\right\rfloor .
\tag{1}
$$
It also does so for every $m\sim c t2^{t/2}$ with fixed $0<c<1/e$. The expected number of resampled sets is at most $(2+o(1))\binom mt 2^{-\binom t2}$ in both ranges. Checking whether a violating set exists incurs a separate computational cost.

## A finite error bound

For integers $m\ge t\ge3$, set $p=2^{-\binom t2}$, $B=\binom mt$, and $\mu=Bp$. For a fixed $t$-set, $d_j=\binom tj\binom{m-t}{t-j}$ counts the other sets meeting it in exactly $j$ vertices for $j<t$. Give impossible binomial coefficients value zero. Define
$$
D=\sum_{j=2}^{t-1}d_j,\qquad
H=p\sum_{j=2}^{t-1}d_j2^{\binom j2},\qquad
\rho=2pD,\qquad y=2p(1+4\rho).
$$
If $\rho\le1/4$, the sampler terminates almost surely and satisfies
$$
h=\mu H+8\mu\rho+\frac{B y^2}{2(1-y)},\qquad
\|Q-U\|_{\rm TV}\le1-e^{-h}\le\min\{1,h\},\qquad
\mathbb E[\text{resampled sets}]\le \frac{By}{1-y}.
\tag{2}
$$
Both $h$ and the expected-update bound can be computed with rational arithmetic using only $t-2$ overlap terms.

To prove (2), associate to each $t$-set the event that it is monochromatic. Its probability is $2p$, and its edge variables meet those of exactly $D$ other events. Since $Dy\le2\rho$ and $(1+4\rho)(1-2\rho)\ge1$ in the specified range, $y(1-y)^D\ge y(1-Dy)\ge2p$. Also $0<y<1$. The Moser–Tardos theorem gives termination and the bound on expected resamplings under these local-lemma weights. [Moser and Tardos, Theorem 1.2](https://arxiv.org/pdf/0903.0544#page=3)

Write $A$ for the fair probability of avoiding every monochromatic $K_t$. For a single valid coloring $\sigma$, the event of seeing that exact configuration has initial probability $2^{-\binom m2}$. The output-event inequality bounds its probability under $Q$ by $2^{-\binom m2}(1-y)^{-B}$. Since $U(\sigma)=2^{-\binom m2}/A$, it follows that $Q(\sigma)/U(\sigma)\le A(1-y)^{-B}$. [Haeupler, Saha and Srinivasan, Theorem 2.2](https://arxiv.org/pdf/1001.1231#page=6)

Given one specified red $t$-clique, the expected number of other red $t$-cliques sharing an edge with it is $H$. Indeed, an overlap of $j$ vertices saves $\binom j2$ edge requirements. Thus the ordered sum of joint probabilities over distinct overlapping red cliques is $\mu H$. Janson's inequality bounds the probability of no red clique by $\exp(-\mu+\mu H/2)$. The same holds for blue. The two avoidance events are respectively decreasing and increasing in the red edge indicators, so Harris's inequality gives $A\le\exp(-2\mu+\mu H)$. [Riordan and Warnke, Theorem 1, formula (3)](https://arxiv.org/pdf/1203.1024#page=2) · [Harris, *A lower bound for the critical probability in a certain percolation process*](https://doi.org/10.1017/S0305004100034241)

Now $-\log(1-y)\le y+y^2/(2(1-y))$ by its series, and $By-2\mu=8\mu\rho$. The pointwise likelihood ratio is therefore at most $e^h$. Summing $\min\{Q(\sigma),U(\sigma)\}\ge e^{-h}Q(\sigma)$ over the valid outputs proves the total-variation bound.

## Why the error tends to zero

Suppose $m\asymp t2^{t/2}$. Containment of specified vertices in a uniform $t$-subset gives $\rho=O(\mu t^4/m^2)$, by summing over pairs in the first $t$-set. The same argument bounds the $j$th term of $H$ by $\mu(t^2/m)^j2^{\binom j2}$. For $2\le j\le t/2$, the ratio of this bound to its $j=2$ value is $[(t^2/m)2^{(j+1)/2}]^{j-2}$. These terms sum to $O(\mu t^4/m^2)$.

For the other end write $j=t-i$, $1\le i\le t/2$. The $j$th term is at most $(tm2^{-t})^i2^{i(i+1)/2}$. After factoring its $i=1$ value, the remaining factor is $[tm2^{-t+(i+2)/2}]^{i-1}$. The quantity in brackets is at most $tm2^{-3t/4+1}=o(1)$. In particular,
$$
H=O(\mu t^4/m^2+tm2^{-t}).
$$
Counting only distinct supports in this estimate is essential. In the range $\rho=o(1)$, (2) consequently gives
$$
h=O\!\left(\frac{\mu^2t^4}{m^2}+\mu t m2^{-t}+\mu p\right).
\tag{3}
$$

At (1), Stirling's formula gives $\mu=(1+o(1))2^{t/2} t^{-2} e^{-w_t}/\sqrt{2\pi}$. The first two terms of (3) are $O(t^{-2}e^{-2w_t})$ and $O(e^{-w_t})$, respectively, and $\rho=o(1)$. For fixed $c<1/e$, $\mu=t^{-1/2}(\sqrt2\,ec)^{t}e^{o(t)}$. The first two terms of (3) then decay exponentially, with respective exponential factors $(ec)^{2t}$ and $(ec)^t$ up to $e^{o(t)}$. In both cases $\mu p=o(1)$ and $By/(1-y)=(2+o(1))\mu$.

## Finite calibration and scope

At $t=128$ and $m=790\,000\,000\,000\,000\,000\,000$, (2) gives total-variation distance below $0.00206$ and fewer than $6.91\times10^{12}$ expected resamplings. The fair input has more than $3.45\times10^{12}$ expected red cliques. The following exact arithmetic checks the bounds.

~~~python
from fractions import Fraction
from math import comb

t, m = 128, 790_000_000_000_000_000_000
p = Fraction(1, 1 << comb(t, 2))
B = comb(m, t)
mu = B * p
overlaps = [comb(t, j) * comb(m - t, t - j) for j in range(2, t)]
rho = 2 * p * sum(overlaps)
H = p * sum(d * (1 << comb(j, 2)) for j, d in enumerate(overlaps, 2))
y = 2 * p * (1 + 4 * rho)
h = mu * H + 8 * mu * rho + B * y**2 / (2 * (1 - y))
assert rho <= Fraction(1, 4) and h < Fraction(206, 100_000)
assert mu > 3_450_000_000_000 and B * y / (1 - y) < 6_910_000_000_000
~~~

A direct implementation can inspect all $B$ sets after each update, at up to $B\binom t2$ edge inspections per pass including the final pass. The expected update count alone does not give a practical algorithm at the calibration order. Formula (1) approaches the coefficient $1/e$ from below. The separate linear-cost window with a **positive** $\tfrac32\log t$ correction concerns extensions of an already uniform avoiding host. Uniform generation from independent edges at Spencer's larger coefficient $\sqrt2/e$ remains a separate question. [Fair avoidance and extensions](FAIR_AVOIDANCE_WINDOW.md) · [Spencer's Ramsey lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)
