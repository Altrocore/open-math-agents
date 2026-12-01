# Which patterns can coexist in a Ramsey coloring at the forbidden size?

Let $S_k=(\sqrt2/e)k2^{k/2}$ and $N_k=\lfloor S_k\exp(-5\ln k/k)\rfloor$. An ordered pattern on $s$ vertices prescribes red or blue for every pair in positions $1,\ldots,s$. A copy is an increasing $s$-tuple with exactly those colors. Its order matters even when two patterns are isomorphic after permuting the positions. Put $e_s=\binom s2$ and $\mu_s(m)=\binom ms 2^{-e_s}$. There is **one** ordered coloring of the positive integers in which all the following hold for every sufficiently large $k$.

1. The prefix $[N_k]$ avoids a monochromatic $K_k$.
2. For $s=k$ and $s=k+1$, **every** ordered $s$-vertex pattern which itself avoids a monochromatic $K_k$ occurs in $[N_k]$ at least $(1-1/k)\mu_s(N_k)$ times. The excluded patterns cannot occur. For both sample sizes the distribution on patterns of a uniformly chosen ordered subset has total variation distance at most $1/k+2\binom{s}{k}2^{-e_k}$ from independent fair edge colors, by summing the deficits below the uniform mass. At $s=k+2$, even the fraction of eligible ordered patterns that can occur on $N_k$ vertices tends to zero.
3. For $s=k$, the pattern counts in item 2 also hold in every subset of $[N_k]$ of size $m\ge S_{k-1}\exp(12\ln k/k)$, with $\mu_k(m)$ in place of $\mu_k(N_k)$. The prefix $[N_{k-1}]$ omits some of those nonmonochromatic patterns. Thus the minimum size forcing every eligible pattern in every subset of this host is $(1+O(\ln k/k))S_{k-1}$.

The coefficient in the host order is Spencer's classical Ramsey lower-bound coefficient. The largest order through which every eligible ordered pattern is represented is exactly $k+1$. To cover sizes below $k$, extend the smaller pattern to any nonmonochromatic pattern of size $k$. An induced order carries its inherited order. [Spencer's lower bound](https://doi.org/10.1016/0097-3165(75)90071-0) · [Alon on induced universality of unconditioned random graphs](https://doi.org/10.1007/s00039-017-0396-9)

## A comparison for arbitrary pattern counts

For any family of subsets in a fair independent edge coloring, specify one pattern on each subset. Let $X$ count successful specifications and let $Y$ count successes after changing every specification to all red. Then for every $0\le z\le1$,
$$
 \mathbb E z^X\le \mathbb E z^Y. \tag{1}
$$
To align one bit, fix all other bits. There are $d$ already successful candidates which do not use it, $a$ surviving candidates requiring red, and $b$ requiring blue. The increase in twice the conditional moment after alignment is $z^d(1-z^a)(1-z^b)\ge0$. Iterate over the bits, using $0^0=1$ at the endpoint. This works for arbitrary finite families of partial bit assignments. [Lean proof](PatternAlignment.lean)

For all $t$-subsets of an $m$-set put $\mu=\mu_t(m)$ and let $\Delta$ sum the joint all-red probabilities over ordered pairs of distinct candidates sharing an edge. Independently test each candidate with probability $p$. The probability of no tested success is the moment at $z=1-p$. Janson's inequality for the all-red events with these extra independent tests bounds this moment by $\exp(-p\mu+p^2\Delta/2)$. Taking $p=\mu/[8(\mu+\Delta)]$, using $-\log(1-p)\le(4/3)p$ and applying Markov's inequality gives
$$
 \Pr(X<\mu/2)\le\exp[-c_0\mu^2/(\mu+\Delta)]
$$
for an absolute $c_0>0$. For $m\ge\lceil S_t\rceil$ the overlap estimate in the [nested construction](NESTED_RAMSEY_WITNESSES.md#lower-tail-probability-on-an-arbitrary-set-of-vertices) bounds this by $\exp(-c_1m^2/t^4)$. Its conditional local-lemma estimate and compactness argument continue to work after testing every one of the $2^{e_t}$ ordered patterns. This adds $O(t^2)$ to the logarithm of the number of tests. Thus the coloring can **also** have at least half the fair expected count of every ordered $t$-pattern on every $m$-subset of $[N_{\lfloor c m/t^4\rfloor}]$, for all $m\ge\lceil S_t\rceil$ and all sufficiently large $t$. The exceptional probability bounds below are summable as well, so the two requirements hold in the same coloring. [Janson and Warnke on lower-tail bounds](https://arxiv.org/abs/1406.1248)

## Keeping all the eligible patterns at the cutoff

Use the finite model on $[N_K]$ for a top level $K\ge k$, and condition on the avoidance event $\mathcal C$ of the nested construction. Its constraints at level $i$ forbid monochromatic $i$-sets in $[N_i]$. Keep a constraint only if its support has fewer than $j$ vertices of $[N_j]$ for each earlier constrained $j<i$. The earliest violation survives this pruning. In this section $s\in\{k,k+1\}$. We fix an eligible pattern $F$, and a particular set $U\subseteq[N_k]$ of size $m$. For $s=k+1$ take $U=[N_k]$. For $s=k$ allow every $U$ in item 3.

Call an $s$-subset $Q$ of $U$ eligible for testing if it misses $[N_{\lfloor k/2\rfloor}]$ and meets every earlier constrained $[N_i]$, $i<k$, in fewer than $i$ vertices. The number of such subsets is $(1-O(k^{-5}))\binom ms$ uniformly in the indicated $U,s$. Here are details. The chance to hit $[N_{\lfloor k/2\rfloor}]$ is exponentially small. For $k/2<i\le0.9k$ even hitting $[N_i]$ has exponentially small probability. For $0.9k<i\le k-2$ the fraction of the population in $[N_i]$ is at most $1/\sqrt2+o(1)$, giving an exponentially small upper tail for $i$ hits by the hypergeometric tail bound. For $i=k-1$ the population fraction inside is $u\le\exp[-(12+o(1))\ln k/k]$, since $m\ge S_{k-1}\exp(12\ln k/k)$ in both cases eventually. The probability that at least $k-1$ draws are inside is at most $\binom{s}{k-1}u^{k-1}=O(k^{-8})$.

Temporarily add one test event per eligible $Q$ that its ordered colors equal $F$ and its own independent coin of probability $\theta$ is selected. Its probability is $p_A=\theta 2^{-e_s}$. The enlarged family still satisfies the asymmetric local lemma with weight twice the probability of each event. In fact at the added level the total weights through any edge are at most $O(k^{-11/2})$. This follows from the binomial count as in (1) of the nested construction, since $\mu_{k+1}(N_k)\le\mu_k(N_k)$ eventually. An old or new support uses at most $(i+1)^2$ edges in $[N_i]$ at every level, interpreting the added level as $i=k$. Thus its total neighbor weight is $O(\sum_{i\ge t_0}i^{-7/2})$, made smaller than $1/2$ by the choice of starting level $t_0$. For the union of two such supports the neighborhood weight relevant to the union of their **edge-variable sets** is bounded by twice this bound. The conditional local lemma therefore bounds any joint event on those variables, given avoidance of any subcollection, by a constant times its unconditioned probability. This statement applies to auxiliary test coins too. [Conditional local lemma](https://arxiv.org/abs/1001.1231)

Fix one test event $A$ on $Q$. The following estimate is uniform in $K$, in the eligible pattern and in $Q$:
$$
 \sum_{B\sim A,\ B\ne A}\Pr(B\mid A)=O(k^{-5/2}). \tag{2}
$$
A neighbor shares $\ell\ge2$ vertices. At old level $i$ its probability conditional on $A$ is at most $2\cdot2^{-e_i+e_\ell}$. There are no neighbors for $i\le\lfloor k/2\rfloor$. Full containment $\ell=i$ cannot occur below $k$ by pruning of $Q$. At $i=k$ it gives zero joint probability because $F$ avoids $K_k$ in both colors. Above $k$ the old support has fewer than $k$ vertices in $[N_k]$, again by pruning.

For $2\le\ell\le i/2$, summing the conditional probabilities costs at most
$$
 2\binom{N_i}{i}2^{-e_i}\sum_{\ell=2}^{\lfloor i/2\rfloor}
 \left(\frac{i(i+1)}{N_i}\right)^\ell 2^{e_\ell}
 =O(i^{-7/2}).
$$
Indeed a random $i$-set contains a specified $\ell$-set with probability at most $(i/N_i)^\ell$, and $|Q\cap[N_i]|\le i+1$. The sum is bounded by a constant times the $\ell=2$ term since the ratio to that term is at most $[(i(i+1)/N_i)2^{(\ell+1)/2}]^{\ell-2}$. For $i/2<\ell<i$ set $d=i-\ell\ge1$. The number is at most $\binom{i+1}{d+1}\binom{N_i}{d}$. The conditional sum is bounded by
$$
 2(i+1)\sum_{d=1}^{\lfloor i/2\rfloor}
 [(i+1)N_i\,2^{-3i/4+1/2}]^d=e^{-\Omega(i)}.
$$
The same split for the other tests uses supports of size $s$ in the universe $N_k$, with total expected count at most $\mu_k(N_k)$; no two test supports coincide. Since $s\le k+1$, $N_k\asymp s2^{s/2}$ and the same estimates give $O(k^{-7/2})$. Summing proves (2).

Order the tests arbitrarily. When processing $A$, let $H$ consist of all old constraints and the earlier tests. Separate out those disjoint from its variables as $H_0$. The event $A$ is independent of the joint avoidance of $H_0$. Dividing by a conditional probability at most one and using a union bound gives
$$
 \Pr(A\mid\text{avoid }H)
 \ge p_A-\sum_{B\in H\setminus H_0}\Pr(A\cap B\mid\text{avoid }H_0)
 \ge p_A(1-O(k^{-5/2})).
$$
The last step uses the two-support conditional bound and (2). Multiply the successive conditional failure probabilities. With $X$ the unthinned number of all copies in $U$, this gives
$$
 \mathbb E[(1-\theta)^X\mid\mathcal C]
 \le \exp[-\theta(1-O(k^{-5/2}))\mu_s(m)].
$$
The discarded supports only increase $X$. Take $\theta=1/(2k)$ and apply Markov's inequality. Since $-\log(1-\theta)\le\theta+\theta^2$ at these values, the conditioned probability of $X<(1-1/k)\mu_s(m)$ is at most $\exp[-c_2\mu_s(m)/k^2]$ for an absolute $c_2>0$.

At the lower size in item 3, Stirling's formula gives $\mu_k(m)\asymp 2^{k/2}k^{23/2}$ when $m$ is rounded up. This estimate increases with $m$ as a lower bound. It absorbs the union over at most $2^{N_k}$ choices of $U$ and $2^{e_k}$ patterns. For $s=k+1$, $\mu_{k+1}(N_k)\asymp 2^{k/2}k^{-11/2}$ suffices for the union over patterns on the whole prefix. Both failure bounds are summable over $k$ and their tails tend to zero, uniformly in $K$. Compactness gives the infinite coloring. The lower witness for the subset threshold is $[N_{k-1}]$: a red $K_k$ with just one edge changed to blue contains a red $K_{k-1}$ and cannot appear there. At $s=k+2$, $\mu_{k+2}(N_k)=O(k^{-11/2})$, whereas at most a $2\binom{k+2}k2^{-e_k}$ fraction of all ordered patterns have an intrinsic monochromatic $K_k$. There are too few subsets to cover more than an $o(1)$ fraction of the eligible patterns.

## What this tells us about actual Ramsey numbers

For $M_t=R(t,t)-1$ let $H_t(k)$ denote the largest $K_t$-avoiding induced order in $[N_k]$. For $k\ge t\ge t_0$, after increasing the starting threshold $t_0$,
$$
 \min\{M_t,k+1\}\le H_t(k)\le M_t,\qquad H_t(k)\ge N_t .
$$
For the first lower bound take the indicated number of vertices in an actual extremizer. If it has fewer than $k$ vertices, extend its ordered pattern to a nonmonochromatic $k$-vertex pattern; otherwise the pattern is already eligible for item 2. In particular these prefixes exactly realize $M_t$ once $k+1\ge M_t$. Over the range $k\le c S_t/t^4$ their induced orders are instead $(1+O(\ln t/t))S_t$, by the large-subset estimate. In the logarithmically separated regimes this distinguishes attainment of the true largest order from compatibility with the classical lower bound.

In fact uniformly for $k\ge t\ge t_0$,
$$
 \log H_t(k)=\min\{\log M_t,\max(\log S_t,\log k)\}+O(\log t).
$$
For the upper bound, if $H_t(k)\ge m_t$, apply the large-subset conclusion with $m=H_t(k)$ to obtain $H_t(k)<kt^4/c$. The other case gives $H_t(k)<m_t$ directly. For the lower bound use $N_t/S_t\to1$ and the preceding minimum. The error is independent of how quickly the two indices separate.

Let $L_t$ be the first level $k\ge t$ at which $H_t(k)$ attains its eventual value. The preceding estimates imply an approximation for the actual Ramsey roots:
$$
 \frac{\log R(t,t)}{t}
 = \max\!\left\{\frac{\log 2}{2},\frac{\log L_t}{t}\right\}
   +O\!\left(\frac{\log t}{t}\right).
$$
Indeed $L_t\le M_t$ eventually, and $M_t\ge N_t$. If $M_t\ge m_t=\lceil S_t\rceil$, apply the large-subset statement with $m=M_t$. No $m$-vertex $t$-avoider occurs through level $\lfloor cm/t^4\rfloor$, whence $M_t<L_t t^4/c$. If $M_t<m_t$, it already lies between $N_t$ and $m_t$. These two cases prove the formula without having to specify any extremizer in the construction. A bound $L_t\le(\sqrt2+o(1))^t$ would give convergence to $\sqrt2$. We do not have that bound.

The polynomial factor in the lower bound on $L_t$ improves on any subsequence with $M_t\ge 2^{(1/2+\delta)t}$ for fixed $\delta>0$. The coloring can simultaneously satisfy
$$
 c_\delta M_t/t < L_t\le M_t
$$
eventually on each such subsequence. Indeed the [one-color avoidance estimate](AVOIDANCE_ENTROPY.md#the-cost-of-destroying-every-k-clique) bounds the unconditioned chance that an $m$-set has no red $K_t$ by $\exp[-a_\delta m^2/t]$ for $m\ge2^{(1/2+\delta)t}$. Equation (1) at $z=0$ gives the same bound for the absence of any prescribed ordered $t$-pattern. The cost of conditioning on the nested prefixes is $o(m^2/t^4)$ in the logarithm. Testing every $m$-set in the prefix of level $\lfloor c_\delta m/t\rfloor$ and every ordered $t$-pattern therefore still gives a summable failure probability when $c_\delta$ is sufficiently small. To obtain one coloring for all $\delta$, take $\delta=1/j$ for positive integers $j$ and start the $j$th group of tests sufficiently late that its failure sum is below $2^{-j-3}$. Compactness again applies. Use $m=M_t$ to deduce the displayed bound.

## First occurrence of a prescribed ordered witness

One can additionally prescribe, before constructing the coloring, at most one ordered graph $P_m$ of each sufficiently large order $m$. If $P_m$ has no monochromatic clique of size $m-1$, its first appearance among the prefixes $[N_k]$ occurs **exactly at level $k=m-1$**. Its first appearance up to arbitrary permutation of the vertices occurs strictly after $\lfloor m-2\log_2 m\rfloor$ and no later than $m-1$. In particular, fix one ordered largest $K_t$-avoider of order $m=M_t$ for every sufficiently large $t$. The numbers $M_t$ increase strictly, since appending one new vertex to a $K_t$-avoider still avoids $K_{t+1}$. They grow exponentially, so $t<m-1$ eventually. These prescribed optimal witnesses can all be included with the stated first occurrences. This last statement takes the witnesses as input; it does not compute their orders.

For the upper bound apply item 2 at $k=m-1$. For the lower bounds use the original conditioned model on $[N_K]$, testing an occurrence on an $m$-set $Q\subseteq[N_j]$ for $j=m-2$ or $j=\lfloor m-2\log_2 m\rfloor$ and $K\ge j$. The unconditioned probability for one specified pattern on these ordered positions is $2^{-e_m}$. For $i>\lfloor m/2\rfloor$, the sum of weights of nested constraints touching a pair of $Q$ is $O(m^2\sum_{i>m/2}i^{-11/2})=o(1)$. At earlier levels only pairs from $Q\cap[N_{\lfloor m/2\rfloor}]$ contribute. If its size is $l$, twice the total earlier weight is at most $\epsilon l^2$, where $\epsilon$ can be made smaller than $(\ln2)/10$ by increasing $t_0$. Thus (2) of the nested construction increases the probability for $Q$ by a factor at most $\exp(o(1)+\epsilon l^2)$. Averaged over uniform $m$-sets in $[N_j]$ this is $1+o(1)$ for both indices: $\Pr(l\ge h)\le[mN_{\lfloor m/2\rfloor}/N_j]^h\le\exp[-((\ln2)/4-o(1))mh]$, and $h^2\le mh$.

At $j=m-2$ the expected number of ordered copies is therefore at most $(1+o(1))\mu_m(N_{m-2})=O(m^{-11/2})$. At $j=\lfloor m-2\log_2 m\rfloor$ the expected number of copies up to isomorphism is at most $(1+o(1))N_j^m2^{-e_m}\le(2/e+o(1))^m$, allowing every permutation. The two bounds are summable over $m$, so the extra constraints coexist with the previous conclusions by the same union bound and compactness. Without prescription, the level $m-1$ upper bound holds for every eligible pattern simultaneously.
