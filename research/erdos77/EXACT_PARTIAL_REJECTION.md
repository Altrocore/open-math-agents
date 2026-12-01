# How often exact partial rejection accepts a Ramsey coloring

Let $A=A_t(m)$ be the probability that a fair independent red–blue coloring of $K_m$ avoids monochromatic $K_t$. Consider Guo, Jerrum and Liu's general partial-rejection sampler, Algorithm 6 with Algorithm 5 selecting the resampling sets. There is one bit per edge and one event for each $t$-set that all its edges have the same color. Let $N$ count the assignments tested, starting with the initial fair assignment. Thus $N-1$ counts the rounds which redraw variables.

At the Spencer scale $m=(\sqrt2/e+o(1))t2^{t/2}$, along indices where $A>0$,
$$
\log\mathbb E N=(1+o(1))\log(1/A).
\tag{1}
$$
Ordinary independent rejection takes $1/A$ trials in expectation. Formula (1) proves equality of the leading logarithmic costs for this particular exact sampler. The algorithm outputs the uniform law on valid colorings when it terminates. If $A=0$, it cannot terminate. The claim assumes existence at the orders tested, including any rounding or lower-order correction in the Spencer scale. [Guo, Jerrum and Liu, *Uniform Sampling Through the Lovász Local Lemma*, Algorithms 5–6 and Theorem 24](https://arxiv.org/pdf/1611.01647#page=15)

## The edge variables outside a resampling set

Use the dependency graph in which distinct events are adjacent when they share an edge variable. In a nonterminal assignment $\sigma$, let $\mathcal S=\operatorname{Res}(\sigma)$ and let $F$ be the union of its events' edge variables. Mark the edges in $F$ by their current colors and call every other edge white. These marks record the assignment **before** the redraw. Since a bad event occurred, $F$ is nonempty.

The selected set $\mathcal S$ is *unblocking* in the terminology of Definition 20 and Lemma 21. In particular, each event on its external boundary is inconsistent with $\sigma$ restricted to the variables of $\mathcal S$. Consequently no $t$-set can have both a white edge and a nonempty set of marked edges all of one color. Such a support could not belong to $\mathcal S$ because it contains a white edge. It would touch $\mathcal S$ and its monochromatic event would be consistent with the marks. This argument also works if each support has separate red and blue bad events. [Definition 20 and Lemma 21](https://arxiv.org/pdf/1611.01647#page=15)

The graph of white edges has clique number at most $r=2t-4$. Suppose it had a white clique $X$ on $2t-3$ vertices. If a vertex $v$ outside $X$ has a marked edge into $X$, choose the more frequent of the two mark colors among its marked edges to $X$. The vertices reached by that color together with those reached by white edges number at least $\lceil|X|/2\rceil=t-1$. Choose $t-1$ of them including a marked neighbor. With $v$ they contradict the preceding boundary property. Thus all edges between $X$ and its exterior are white. Any edge of $F$, necessarily outside $X$, together with $t-2$ vertices of $X$ gives the same contradiction.

Conditional on any positive-probability log prefix of nonempty resampling sets, the next assignment has the fair product law conditioned on avoiding the events outside the closed dependency neighborhood of the **last** resampling set. These exterior events are exactly those supported on white cliques of size $t$. Let $P_{\rm ext}$ be their joint avoidance probability in a fresh fair assignment. The probability the algorithm next terminates, conditional on this log prefix, is exactly $A/P_{\rm ext}$. The conditioning is on the resampling sets, without fixing the actual colors revealed in previous rounds. [Guo, Jerrum and Liu, Lemma 23](https://arxiv.org/pdf/1611.01647#page=17)

## A finite bound on rounds

Assume $m\ge t\ge4$. Write $p=2^{-\binom t2}$, $B=\binom mt$ and $\mu=Bp$. The boundary property also rules out an induced $K_t$ minus a single edge in the white graph. Its one missing edge would be the only marked edge. Hence two distinct maximal white cliques meet in at most $t-3$ vertices. Indeed, there must be a nonwhite pair between their set differences, since otherwise their union is a clique. The endpoints of such a pair and $t-2$ common vertices would induce the forbidden graph.

Every white $(t-2)$-clique therefore belongs to a unique maximal white clique. In a maximal white clique of size $u\ge t$, where $u\le r=2t-4$, the ratio of $t$-sets to $(t-2)$-sets is
$$
\frac{(u-t+2)(u-t+1)}{t(t-1)}
\le\frac{(t-2)(t-3)}{t(t-1)}.
$$
Summing over maximal cliques yields at most $Q$ exterior supports. For a fixed white edge, apply the same count to subsets containing its two endpoints. The ratio is now $(u-t+2)(u-t+1)/[(t-2)(t-3)]\le1$, so at most $\binom{m-2}{t-4}$ white $t$-cliques contain the edge. In particular every exterior support has at most $D$ other supports sharing an edge, where
$$
Q=\binom m{t-2}\frac{(t-2)(t-3)}{t(t-1)},\qquad
D=\binom t2\binom{m-2}{t-4}.
$$

For the finite check it suffices that $4pD\le1/2$. The exterior monochromatic events have probability $2p$ under fresh fair bits. Give each support local-lemma weight $y=4p$. The product over its neighbors is at least $1-Dy\ge1/2$, so the local lemma gives
$$
P_{\rm ext}\ge(1-4p)^{Q}\ge e^{-L},
\qquad L=\frac{4pQ}{1-4p}.
$$
This estimate uses only the exterior family and also applies with split color events by grouping them by support in the probability $P_{\rm ext}$. Thus every conditional success probability lies between $A$ and $\min(1,Ae^L)$, as does the first-trial probability $A$. Bounding the tails of $N$ by geometric tails gives
$$
\max\{0,\log(1/A)-L\}\ \le\ \log\mathbb E N\ \le\ \log(1/A)
\qquad(A>0).
\tag{2}
$$

A fully computable lower bound in (2) follows by putting
$$
H=p\sum_{j=2}^{t-1}\binom tj\binom{m-t}{t-j}2^{\binom j2},
\qquad
\log\mathbb E N\ \ge\ \max\!\left\{0,\frac{2\mu}{1+H}-L,\,2\mu-\mu H-L\right\},
\tag{3}
$$
where impossible binomial coefficients are zero. For red cliques alone the ordered sum of joint probabilities of distinct supports sharing an edge is $\mu H$. The two Janson bounds on the probability of no red clique are $\exp[-\mu/(1+H)]$ and $\exp[-\mu+\mu H/2]$. The event of no blue clique is increasing in the red bits, and the event of no red clique is decreasing. Harris's inequality bounds their intersection probability by the product of the marginal probabilities, proving (3). [Janson, exponential inequalities](https://doi.org/10.1002/rsa.3240010209) · [Janson and Warnke, formula (2)](https://arxiv.org/pdf/1406.1248#page=1) · [Harris's inequality](https://doi.org/10.1017/S0305004100034241)

For $t=128$ and $m=790\,000\,000\,000\,000\,000\,000$, rational substitution in (3) gives
$$
4pD<8\cdot10^{-59},\qquad
L<3.49\cdot10^{-25},\qquad
2\mu-\mu H-L>6\,907\,689\,859\,810.6324401053.
$$
Thus the expected number of redraw rounds is at least the exponential of the displayed lower bound minus one. Existence at these parameters follows from the full-family local-lemma test, which also yields a total-variation error below $0.00206$ for an approximate sampler. [Exact arithmetic for the full-family test](GLOBAL_RAMSEY_SAMPLER.md#finite-calibration-and-scope)

## Comparing the exponents

Let $m=(c+o(1))t2^{t/2}$ for a fixed $c>0$, and put $V=\mu t^4/m^2$. Directly from the binomial ratios and Stirling's formula,
$$
\frac QB=\frac{(t-2)(t-3)}{(m-t+1)(m-t+2)}
=O(t^2/m^2),\qquad
pD=O(\mu t^6/m^4),\qquad
V=(ce/\sqrt2)^t e^{o(t)}.
$$
The overlap sum satisfies $H=O(V+tm2^{-t})$. For $2\le j\le t/2$ its terms are at most $\mu(t^2/m)^j2^{\binom j2}$ by hypergeometric containment. After division by the $j=2$ bound, the remaining factor is $[(t^2/m)2^{(j+1)/2}]^{j-2}$, summable uniformly. For $j=t-i$ with $1\le i\le t/2$, the bound is $(tm2^{-t})^i2^{i(i+1)/2}$. Dividing by $2tm2^{-t}$ leaves $[tm2^{-t+(i+2)/2}]^{i-1}$, again summable. [Detailed overlap calculation](GLOBAL_RAMSEY_SAMPLER.md#why-the-error-tends-to-zero)

For fixed $c<2\sqrt2/e$, Stirling gives $\mu t^6/m^4=(ce/(2\sqrt2))^t e^{o(t)}=o(1)$. Hence the exterior local-lemma test holds eventually. On this range (3)'s Janson estimate for the fair acceptance cost gives
$$
\frac{L}{\log(1/A)}
\le O\!\left(\frac{t^2}{m^2}(1+V+tm2^{-t})\right)=o(1).
$$
This proves (1) wherever $A>0$, including $c=\sqrt2/e$. If $\mu\to\infty$, the bound $\log(1/A)\ge 2\mu/(1+H)$ tends to infinity, so the redraw count and the trial count also have the same leading logarithmic cost. For fixed $c<\sqrt2/e$ with $\mu\to\infty$, the fair avoidance estimate gives $\log\mathbb E N=(2+o(1))\mu$. The approximate sampler reaches the leading coefficient $1/e$ with vanishing total-variation error under the lower-order correction specified in its theorem. [Fair avoidance estimate](FAIR_AVOIDANCE_WINDOW.md) · [Approximate sampling theorem](GLOBAL_RAMSEY_SAMPLER.md)
