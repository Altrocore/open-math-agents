# Counting avoiding colorings below the Spencer order

Let $A_t(m)$ be the probability that a uniformly random red–blue coloring of $K_m$ contains no monochromatic $K_t$. There are exactly $2^{\binom m2} A_t(m)$ labeled avoiding colorings. Write $p=2^{-\binom t2}$ and $\mu=\binom mt p$ for the expected number of red cliques.

**Count.** Suppose $m\sim c t2^{t/2}$ for a fixed $0<c<\sqrt2/e$. Then
$$
-\log A_t(m)=(2+o(1))\mu.
$$
The same proof applies when $m\asymp t2^{t/2}$ and $\mu t^4/m^2\to0$. In particular, it reaches $m=\lfloor(\sqrt2/e)t2^{t/2}\exp[-(\tfrac32\log t+w_t)/t]\rfloor$ when $w_t\to\infty$ and $w_t=o(t)$. All logarithms are natural. The statement estimates the logarithm of a rare probability, which can be much smaller than an absolute-error Poisson approximation can resolve. Godbole, Skipper and Sunley studied Poisson approximation for these clique counts. [Earlier distributional work](https://doi.org/10.1007/978-1-4612-0801-3_6) · [Spencer's lower-bound construction](https://doi.org/10.1016/0097-3165(75)90071-0)

**Exponential cost per vertex.** For fixed $x\in\mathbb R$, let
$$
m=\left\lfloor \frac{t}{e}2^{t/2}
\exp\!\left(\frac{\tfrac32\log t+x}{t}\right)\right\rfloor .
$$
Then
$$
-\frac{\log A_t(m)}{m}\ \longrightarrow\ \frac{2e^{x+1}}{\sqrt{2\pi}} .
$$
The constant at $x=0$ is about $2.169$. Stirling's formula gives $\binom mt=(1+o(1))m^t/t!$ since $t^2/m\to0$, and
$$
\log(\mu/m)=1+x-\tfrac12\log(2\pi)
  -\frac{\tfrac32\log t+x+1/12}{t}+O(t^{-3})
$$
at the stated order. This window describes how fast the fraction of avoiding colorings falls. Determining the order where the last such coloring disappears is the extremal question in Erdős #77.

## Two probability bounds

Put $B=\binom mt$ and let $D=B-\binom{m-t}{t}-t\binom{m-t}{t-1}-1$. This counts the other supports sharing at least one edge with a fixed $t$-set. Let $\rho=2pD$. A union bound over the $\binom t2$ pairs shows $D/(B)\le\binom t2 t(t-1)/(m(m-1))$. Thus $\rho=O(\mu t^4/m^2)=o(1)$. For the fixed-$c$ statement this follows from Stirling, which gives $\mu t^4/m^2=O_c(t^{3/2}(ce/\sqrt2)^t)$. The same calculation with the displayed $w_t$ gives $O(e^{-w_t})$.

Each support is monochromatic with probability $2p$. Supports not sharing an edge depend on disjoint edge variables. When $\rho\le1/4$, give each bad event weight $y=2p(1+4\rho)$. For $y<1$ the inequalities
$$
y(1-y)^D\ge y(1-Dy)\ge2p
$$
follow from $Dy\le2\rho$ and $(1+4\rho)(1-2\rho)\ge1$. The product bound in the local lemma gives $A_t(m)\ge(1-y)^B$. Thus $-\log A_t(m)\le By/(1-y)=(2+o(1))\mu$. [Local-lemma conditioning argument](NESTED_RAMSEY_WITNESSES.md#conditioning-on-the-nested-prefixes)

For the other direction condition on a particular red clique. The expected number of other red cliques sharing an edge with it is
$$
H=\sum_{j=2}^{t-1}\binom tj\binom{m-t}{t-j}\,p\,2^{\binom j2}.
$$
We show $H=o(1)$. For $2\le j\le t/2$, the summand is at most $\mu(t^2/m)^j2^{\binom j2}$ by a union bound on $j$ positions of an independently chosen $t$-set. After division by its $j=2$ bound, this bound has ratio $[(t^2/m)2^{(j+1)/2}]^{j-2}$. Its sum is $O(\mu t^4/m^2)$. At the other end put $j=t-i$, $1\le i\le t/2$. The summand is at most $[tm\,2^{-3t/4+1/2}]^i$ using $\binom t2-\binom{t-i}{2}=ti-i(i+1)/2$. This geometric sum is $o(1)$. The argument excludes the identical support throughout. [Related overlap calculation](NESTED_RAMSEY_WITNESSES.md#lower-tail-probability-on-an-arbitrary-set-of-vertices)

The ordered sum of joint probabilities over distinct dependent red clique events is $\mu H$. The first Janson inequality bounds the probability of no red clique by $\exp(-\mu+\mu H/2)$. The event of no red clique is decreasing in the red edges, while the event of no blue clique is increasing in them. Harris's inequality bounds their intersection by the product of the marginal probabilities. By symmetry $-\log A_t(m)\ge\mu(2-H)$. Combining the bounds proves the count. For one specified color the same argument gives $-\log\Pr(\text{no red }K_t)=(1+o(1))\mu$, with the probability lower bound obtained by positive correlation of the decreasing individual miss events. [Janson's inequality](https://doi.org/10.1002/rsa.3240010209) · [Harris's correlation inequality](https://doi.org/10.1017/S0305004100034241)

## Exact finite checks

The inequalities $\mu(2-H)/m\le-\log A_t(m)/m\le By/[m(1-y)]$ have rational endpoints. These are outward-rounded enclosures at two orders near $x=0$. Computing them uses integer binomial coefficients and rational arithmetic.

| $t$ | $m$ | Lower bound | Upper bound |
|---:|---:|---:|---:|
| 64 | 111475055301 | 1.964741545 | 1.966009138 |
| 128 | 919452032291764814586 | 2.047660408 | 2.047660409 |

The computation includes the local-lemma weight check and all nonidentical overlap sizes. Its inputs are the displayed integers and are independent of any floating-point approximation to the center. The one-color version also bounds the number of vertex types required by a random model to find avoiders with at least exponentially small probability. [Exact replay](verify_fair_avoidance_window.py) · [Application to type counts](TYPE_ENTROPY.md)
