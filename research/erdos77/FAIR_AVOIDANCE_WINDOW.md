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

## How many extensions does an individual avoiding coloring have?

At the displayed $x$-window, draw an old labeled coloring $G$ uniformly from all $t$-avoiders on $m$ vertices. For an integer $d\ge1$ let $S_d(G)$ be the fraction of assignments of all the new edge colors that successfully extend it to an avoider on $m+d$ vertices. If $d=o(m/t^5)$, define
$$
\lambda_d=2p\left(\binom{m+d}{t}-\binom mt\right).
$$
Then $\mathbb E[(S_d(G)e^{\lambda_d}-1)^2]\to0$. For one new vertex this says that almost every old avoider has $(1+o(1))2^m\exp[-2p\binom m{t-1}]$ admissible stars, in the sense of relative convergence in probability. The exponential cost per forbidden vertex satisfies $\lambda_1/t\to 2e^{x+1}/\sqrt{2\pi}$. This concerns genuine avoiding hosts sampled uniformly at the indicated order. Spencer's construction already supplies larger hosts.

To prove it, work temporarily on $N=m+2d$ vertices with fair independent edge colors and define $B,D,H,\rho,y$ at order $N$ as above. Write $E_Q$ for the event that a particular support $Q$ is monochromatic. If $\mathcal C$ is any family of other supports whose bad events are being avoided, the local lemma gives
$$
2p[1-(1-y)^{-2(D+1)}H]\le
\Pr(E_Q\mid\text{no event in }\mathcal C)\le y.
$$
For the lower bound first condition only on the far supports in $\mathcal C$, those sharing no edge with $Q$. Their joint avoidance is independent of $E_Q$. Subtract from $2p$ the sum over the near supports $T$ of $\Pr(E_Q\cap E_T\mid\text{no far event})$. Dividing the resulting joint probability by the conditional probability of no near event can only increase it. For each subtracted term, the local-lemma conditioning bound multiplies the unconditioned joint probability by at most $(1-y)^{-2(D+1)}$: at most $2(D+1)$ supports touch an edge variable used by the joint event. Conditional on $E_Q$, the shared edge forces $T$ to have the color of $Q$; the remaining edges give exactly the summands of $H$. This proves the lower bound. The usual local-lemma induction gives the stated upper bound. [Arbitrary-event conditioning bound](NESTED_RAMSEY_WITNESSES.md#conditioning-on-the-nested-prefixes)

At $N=m+2d$ we have $N/m=1+o(t^{-5})$ and $\binom Nt p=\Theta(m)$. For the large-overlap sum a sharper bound on its $i$th term is $u_i=(tN2^{-t})^i2^{i(i+1)/2}$. For $1\le i\le t/2$, $u_i/u_1=[tN2^{-t+(i+2)/2}]^{i-1}$. The sum is thus $O(tN2^{-t})=O(t^3/m)$. Together with the small-overlap estimate this gives $H+\rho=O(t^4/m)$. Hence every remaining support has conditional failure probability $2p[1+O(t^4/m)]$, uniformly over $\mathcal C$.

For the first moment, impose avoidance on the old graph first and then on all additional $t$-sets in the first new batch together with the old graph. For the second moment use two disjoint batches of $d$ new vertices, each required to extend the same old graph. Given $G$, their extension trials are independent, and edges between the two batches play no role. For $r=1,2$ this tests exactly $r[\binom{m+d}{t}-\binom mt]$ additional supports. Multiplying the conditional survival probabilities and taking logarithms yields
$$
\log\mathbb E[S_d(G)^r]=-r\lambda_d+O(\lambda_d t^4/m).
$$
Here $\lambda_d=O(dt)$ by the binomial increment and $dt/m=o(1)$. The logarithmic error tends to zero by hypothesis. The two moment estimates give the asserted mean-square convergence. The same conditioning bound also gives an effective finite calculation of the first moment.

## Extending the host by resampling the edges of a violating clique

Work at the same fixed-$x$ window with one new vertex. A fair star has $m$ independent bits. Each old monochromatic clique $C$ of order $r=t-1$ gives one bad event: every bit indexed by $C$ takes its color. The probability of that event is $2^{-r}$. When a bad event occurs, resample just those $r$ bits and repeat until the coloring is valid. The Moser–Tardos theorem gives a bound on the number of these updates when the dependencies among the constraints are small. Applying it here requires a bound on the old host, which is drawn uniformly from the avoiding graphs. [Moser and Tardos, Theorem 1.2](https://arxiv.org/abs/0903.0544)

Let $Y_v=2^{-r}\#\{C:v\in C\}$ and $\lambda=\lambda_1$. With probability $1-O(t^6/m)$, every old vertex satisfies $Y_v\le1/(4r)$. Here are the estimates. In an unconditioned fair host $\mathbb E Y_v=r\lambda/m$. Conditioning on old avoidance increases the probability of any pair of specified $r$-sets both being monochromatic by at most $(1-y)^{-2(D+1)}$, taking the parameters on $m$ vertices. Enlarge each support to a $t$-set to bound the number of neighboring constraints. The analogous bound for an individual set has exponent $D+1$.

For two uniform $r$-sets through $v$, write $J$ for their intersection size. Their fair joint monochromatic probability divided by the product of the marginals is at most $2^{\binom J2}$. We have $\mathbb E 2^{\binom J2}=1+o(1)$. At $J=1+i\le 1+r/2$, the contribution for $i\ge1$ is at most $[r^2/(m-1)]^i2^{i(i+1)/2}$ by sampling without replacement. Its sum is $o(1)$ by a geometric bound. At $J=r-i$ the contribution relative to the identical-set term is at most $[rm2^{-3r/4+1/2}]^i$ for $0\le i\le r/2$. The identical-set term itself is $2^{\binom r2}/\binom{m-1}{r-1}=2m/(r\lambda 2^r)=o(1)$. Thus under old avoidance $\mathbb E\sum_v Y_v^2\le(1+o(1))r^2\lambda^2/m$. Markov's inequality with cutoff $1/(4r)$ proves the claim.

On a host passing the cutoff, give every star constraint local-lemma weight $2\cdot2^{-r}$. The sum of the weights of the constraints meeting any fixed $C$ is at most $2\sum_{v\in C}Y_v\le1/2$. The product condition therefore holds. The algorithm terminates almost surely, with expected updates at most $2\sum_C2^{-r}/(1-2^{1-r})$. Averaged over the qualifying hosts this is at most $(2+o(1))\lambda=O(t)$ by the individual-set conditioning bound. This counts updates given a way to find a currently violated constraint. Generating the old avoiding host, examining its cliques and finding violations have their own costs. The new coloring need not have the uniform larger-host distribution.

If the list of its monochromatic $r$-cliques is supplied with the host, violations can be maintained explicitly. Build for each vertex a list of its incident constraints, keep the number of disagreeing bits in each constraint, and keep an indexed array of constraints whose count is zero. An update to $r$ bits visits at most $2^r/4$ incidences on a qualifying host, by the cutoff on $Y_v$. Each visit updates a count and its membership in the array in constant time. Reading the lists and building the index costs $O(m+r\#\{C\})$ operations with expected value $O(t^2 2^t)=O(m^2)$ over qualifying hosts. The expected work of the subsequent updates is $O(t2^t)$. Hence with the list supplied the whole extension costs $O(m^2)$ expected word operations, counting initialization. Constructing that list from the adjacency matrix is outside this estimate.

## Successive extensions with nearly uniform output

Start with a uniform avoiding host at the fixed-$x$ window. Check the cutoff on the $Y_v$; output a failure symbol if it fails, and otherwise perform the resampling algorithm. The resulting law, including its failure mass, is at total variation distance $O(t^{5/2}/\sqrt m)$ from the uniform law on labeled $(m+1)$-vertex avoiders. Repeating this transition $s=o(\sqrt m/t^{5/2})$ times produces a law at distance $o(1)$ from uniform at order $m+s$. Each step uses the clique list for its current host.

First consider a uniform labeled avoider at order $m+1$. Its old-graph marginal has density $S(G)/\mathbb E S$ with respect to the uniform law at order $m$, where $S=S_1$. Conditional on that old graph, the new star is uniform among its valid stars. By Cauchy–Schwarz the total variation distance of the two old-graph marginals is at most $\tfrac12\sqrt{\mathbb E S^2/(\mathbb E S)^2-1}=O(t^{5/2}/\sqrt m)$, by the quantitative two-moment calculation. Write $\delta$ for the probability of a host failing the cutoff under the uniform old law. Generating a uniformly valid star on a host drawn uniformly from the qualifying old graphs would differ from the uniform larger law by at most $\delta$ plus this marginal error.

It remains to compare resampling with that uniform valid star. Put $p_0=2^{-r}$ and, on a qualifying host, write $W_G=\sum_C p_0$. For each constraint $i$, let $L_i$ be the sum of $p_0$ over its distinct neighbors. Then $L_i\le r\max_vY_v\le1/4$. The local-lemma weights $x_i=p_0(1+4L_i)$ work since $x_j\le2p_0$ and $(1+4L_i)(1-2L_i)\ge1$. Furthermore,
$$
\sum_i-\log(1-x_i)\le\frac{W_G+4\sum_vY_v^2}{1-2p_0}.
$$
Indeed every ordered pair of neighboring constraints shares a vertex, so $\sum_i p_0L_i\le\sum_vY_v^2$.

The output-event theorem of Haeupler, Saha and Srinivasan bounds the resampling probability of *each specified terminal star* by $2^{-m}\prod_i(1-x_i)^{-1}$. The uniform law on valid stars gives each of them mass $2^{-m}/S(G)$. Thus the likelihood ratio is everywhere at most $e^{h(G)}$, where $h(G)=\log S(G)+\sum_i-\log(1-x_i)\ge0$. The conditional total variation distance is at most $1-e^{-h(G)}\le h(G)$: the smaller of the two point masses at any star is at least $e^{-h(G)}$ times its resampling mass. [Haeupler, Saha and Srinivasan, Theorem 2.2](https://arxiv.org/abs/1001.1231)

On averaging over the qualifying old graphs, Jensen gives $\mathbb E_{\rm good}\log S\le \log\mathbb E S-\log(1-\delta)$. Also $\mathbb E W_G\le \lambda(1-y)^{-(D+1)}$ by old-host conditioning. Together with $\log\mathbb E S=-\lambda+O(t^5/m)$, $\mathbb E\sum_vY_v^2=O(t^4/m)$, and $\delta=O(t^6/m)$, these bounds give $\mathbb E_{\rm good}h(G)=O(t^7/m)$. Starting from an unrestricted uniform old graph and reporting failure costs at most an additional $\delta$. Adding the three errors proves the single-step assertion. The constants above can be used uniformly over the stated $s$ successive orders, since the fractional change in the order is $o(1/t)$ and $\binom{m+s}{t}p=\Theta(m)$. Total variation contracts under each randomized transition; telescoping proves the multiple-step assertion.

## Exact finite checks

The inequalities $\mu(2-H)/m\le-\log A_t(m)/m\le By/[m(1-y)]$ have rational endpoints. These are outward-rounded enclosures at two orders near $x=0$. Computing them uses integer binomial coefficients and rational arithmetic.

| $t$ | $m$ | Lower bound | Upper bound |
|---:|---:|---:|---:|
| 64 | 111475055301 | 1.964741545 | 1.966009138 |
| 128 | 919452032291764814586 | 2.047660408 | 2.047660409 |

At the displayed order for $t=128$, two more conclusions follow with rational error bounds.

- For all but a fraction $0.0000077162$ of the old avoiding colorings, the probability of a successful independent star is within $1\%$ of $e^{-\lambda}$, where $\lambda=2p\binom m{127}\simeq262.100532312$ and $e^{-\lambda}\simeq1.48315\cdot10^{-114}$. To check this, use the two-moment proof with $N=m+2$. Write $h_-=2p[1-H/(1-2(D+1)y)]$. Bernoulli's inequality makes this a lower bound for the conditional hazard. Put $u=2\binom m{127}(2p-h_-)$ and $v=\binom m{127}(y/(1-y)-2p)$. The mean-square error is at most $e^u-2e^{-v}+1\le u/(1-u)+2v$, since $0\le u<1$ and $v\ge0$. Multiply by $10^4$ for the stated tail bound.
- A fraction at most $0.0000003110$ of those old hosts can fail the resampling cutoff. Averaging over the qualifying hosts and the algorithm's random bits, the expected number of updates is at most $524.201228$. The check evaluates the finite rooted-overlap sum, uses $(1-y)^{-k}\le(1-ky)^{-1}$ where $ky<1$, and divides the unconditional expected weight bound by the certified qualifying fraction.
- Starting with a uniform avoider at the displayed order, the next **100 successive extensions** differ from a uniform avoider at the final order by at most $0.0096729$ in total variation, including failure. For each intermediate order the mean-square estimate for $S e^\lambda$ is below $1/35001^2$, giving old-marginal error below $1/70000$ by Cauchy–Schwarz and $\mathbb E[S e^\lambda]\ge1-1/35001$. The other errors use the bounds on $\mathbb E_{\rm good}h$ and $2\delta$ above. Across all 100 orders the overlap counts and dependency degrees can be bounded at the largest order. The rooted hypergeometric intersection is stochastically largest at the smallest order, since adding outside vertices to the pool can only displace intersection points in a uniform random priority ordering.

The computation includes the local-lemma weight check and all required overlap sizes. Its inputs are the displayed integers and are independent of any floating-point approximation to the center. The one-color version also bounds the number of vertex types required by a random model to find avoiders with at least exponentially small probability. [Exact replay](verify_fair_avoidance_window.py) · [Application to type counts](TYPE_ENTROPY.md)
