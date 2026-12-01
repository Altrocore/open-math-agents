# Extension losses and entropy at a smaller clique threshold

Write $q_k(v)$ for the proportion of labeled red-blue graphs on $v$ vertices with no monochromatic $K_k$. Set $D_k(v)=-\ln q_k(v)$ and $d_k(v)=D_k(v)/\binom v2$ for $v\ge2$. All logarithms below are natural. The normalization measures the entropy deficit per edge of a uniform labeled avoider.

Fix $s\ge1$. Let $k\to\infty$, $j=k-s$, $p=2^{-s}$, $N=R(k,k)-1$, and $n=N-2s$. Put
$$
 J=\ln\frac{q_k(n)}{q_k(N)},\qquad t=\left\lfloor pn(1-k^{-1/2})\right\rfloor.
$$
If $J=o(n/k)$ along a sequence of indices, then $q_j(t)>0$ eventually and
$$
 d_k(n)\ \ge\ (1-o(1))d_j(t)-o(1/k).                              \tag{1}
$$
This comparison applies even when $t<R(j,j)-1$. For example, suppose that for fixed $c,\epsilon>0$ along a sequence one has $d_j(t)\ge c/k$ and $d_k(n)\le(1-\epsilon)d_j(t)$, with $d_j(t)$ finite. Then $J=\Omega(n/k)$ there. Otherwise a subsequence would have $J=o(n/k)$, contradicting (1).

## Many lower-threshold restrictions of the same graph

Here is the finite counting inequality used in (1). Take $2\le t<n$, $E=\binom n2$, $r=(t/n)^2$, and $b=\binom t2/E$. A $t$-subset is good if its induced graph is a $j$-avoider. Suppose $q_k(n)>0$ and at least an $e^{-L}$ fraction of the labeled $k$-avoiders have at least an $e^{-L}$ fraction of good $t$-subsets. Set
$$
 a=\frac{2(L+\ln(n+1))}{n},
 \quad \kappa_\lambda=\frac{e^\lambda-1}{\lambda},
 \quad T=\left\lceil\frac{\ln(4E)}{2\gamma^2}\right\rceil
$$
for $\lambda,\gamma>0$. Then
$$
 d_k(n)\ \ge \frac{b d_j(t)-(\ln 2)a/\lambda}{r\kappa_\lambda+\gamma}
 -\frac{T\ln\binom nt+L}{E}.                                     \tag{2}
$$

Fix one of the qualifying graphs and choose $S$ uniformly among its good $t$-subsets. Let $\nu$ denote the law of its vertex indicators. Relative to $n$ independent Bernoulli-$(t/n)$ indicators, $\nu$ has relative entropy at most $L+\ln(n+1)$. Indeed $t$ is a mode of $\operatorname{Bin}(n,t/n)$, so the product law assigns all $t$-subsets total mass at least $1/(n+1)$. Within that level it is uniform.

For each vertex pair $e$, put $r_e=\Pr_\nu[e\subset S]$. The sum of the relative entropies of the two-coordinate marginals from their product references is at most $(n-1)$ times the full relative entropy. To see this, expand the pair entropies in vertex order. Conditioning each vertex on all its predecessors can only reduce its entropy, and each vertex occurs in $n-1$ pairs. The log-density of the product reference contributes exactly $n-1$ copies of each single-coordinate term. Mapping each pair to its logical AND can only reduce relative entropy. Thus, with $\operatorname{kl}$ denoting binary relative entropy,
$$
 E^{-1}\sum_e\operatorname{kl}(r_e\Vert r)\le a.
$$
For $u\in[0,1]$ the binary entropy variational inequality gives $\lambda u\le\operatorname{kl}(u\Vert r)+\ln(1+r(e^\lambda-1))$. Multiply this by any weights $0\le h_e\le1$ and sum, using $\ln(1+x)\le x$. We obtain
$$
 E^{-1}\sum_e r_e h_e\le r\kappa_\lambda E^{-1}\sum_e h_e+a/\lambda. \tag{3}
$$

In $T$ independent draws from $\nu$, the empirical inclusion frequency of each fixed pair deviates from $r_e$ by more than $\gamma$ with probability at most $2e^{-2T\gamma^2}$. A union bound over the $E$ pairs gives a tuple of good subsets on which every frequency meets that tolerance. Assign one such ordered tuple to each qualifying graph. There are at most $\binom{n}{t}^{T}$ tuples, so some tuple is assigned to a class $\mathcal C$ of at least $e^{-L} q_k(n)2^E/\binom{n}{t}^{T}$ graphs. [Hoeffding's inequality (1963)](https://www.tandfonline.com/doi/abs/10.1080/01621459.1963.10500830)

Draw a uniform graph from $\mathcal C$ and fix an order on its edges. For each edge put $h_e=1-H(X_e\mid X_{<e})/\ln2$, where the conditioning includes all preceding edges. Its average is $1-\ln|\mathcal C|/(E\ln2)$. Every subset in the assigned tuple induces a $j$-avoider in every member of $\mathcal C$. The entropy of the restricted graph is therefore at most $\binom t2\ln2-D_j(t)$. It is also at least the sum of the full-graph conditional entropies over its edges, by the chain rule and conditioning on fewer predecessors. Consequently $D_j(t)\le(\ln2)\sum_{e\subset S}h_e$ on each of the $T$ subsets.

Let $f_e$ be the inclusion frequencies of the assigned tuple. For any one graph in $\mathcal C$, $|f_e-r_e|\le\gamma$, and (3) holds for all weights, including the weights just calculated for the entire class. Averaging the preceding inequality over the tuple gives
$$
 \frac{D_j(t)}{E\ln2}\le E^{-1}\sum_e f_e h_e
 \le(r\kappa_\lambda+\gamma)\left(1-\frac{\ln|\mathcal C|}{E\ln2}\right)+a/\lambda.
$$
Using the lower bound on $|\mathcal C|$ proves (2).

## Obtaining the two fractions from the extension probability

Take $1\le s\le k-2$, with $R(1,k)=1$. Set $R_*=R(s,k)$ and $K=[\binom{R_*}{s}2^{-\binom s2}]^2$. Assume $n\ge R_*$ and $q_k(n+2s)>0$. For a uniform labeled $k$-avoider $H$ on $n$ vertices let $g_p(H)$ be the chance that a Bernoulli-$p$ sample induces a $j$-avoider. Then
$$
 \mathbb E_H g_p(H)\ \ge\ \alpha:=\frac{q_k(n+2s)}{Kq_k(n)}.     \tag{4}
$$
Indeed, among uniform $(n+2s)$-vertex avoiders two prescribed disjoint sets of size $s$ have probability at least $\binom{R_*}{s}^{-2}$ of being respectively red and blue cliques. For each draw, every $R_*$-subset of the remaining vertices contains a clique of the required color. In a fair graph the prescribed cliques have probability $2^{-2\binom s2}$. Given these cliques and the old graph, their respective common red and blue neighborhoods in the old vertices are independent Bernoulli-$p$ samples. Full avoidance requires the first to avoid a red $K_j$ and the second a blue $K_j$. On a single sample both events are decreasing. Harris's inequality therefore bounds the product of their individual probabilities from above by $g_p(H)$. Accounting for the old graph's avoidance gives (4). In particular $0<\alpha\le1$. [Finite panel comparison](EXTREMAL_COUNT_TRANSFER.md) · [T. E. Harris (1960)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/lower-bound-for-the-critical-probability-in-a-certain-percolation-process/E219E996BB4B19341B06E90E285B31D3)

Let $g_t(H)$ be the fraction of good $t$-subsets. The fractions for successive subset sizes are nonincreasing, by deleting a uniformly chosen vertex. Conditioning on the Bernoulli sample size gives $g_p(H)\le\Pr[\operatorname{Bin}(n,p)<t]+g_t(H)$. If the binomial tail is at most $\alpha/2$, then $\mathbb E g_t(H)\ge\alpha/2$. Since $0\le g_t(H)\le1$, at least an $\alpha/4$ fraction of the hosts satisfy $g_t(H)\ge\alpha/4$. This supplies both hypotheses of (2) with $L=\ln(4/\alpha)$.

At the stated extremal orders $\ln n=\Theta(k)$ by the classical exponential bounds. Since $s$ is fixed, the binomial Ramsey bound gives $\ln K=O_s(\ln k)$ and $n\ge R_*$ eventually. Thus $L=J+\ln K+\ln4=o(n/k)$ under the hypothesis of (1). The chosen $t$ gives a binomial lower tail at most $\exp(-pn/(2k))\le\alpha/2$ eventually. In (2) take $\lambda=\sqrt{ka}$ and $\gamma=1/k$. Then $\lambda=o(1)$, $a/\lambda=o(1/k)$, $r\to p^2>0$, $b/r\to1$, and $T=O(k^3)$. The cost $(T\ln\binom nt+L)/E$ is $o(1/k)$ since $n$ is exponential in $k$. These estimates give (1).

The fixed-$s$ assumption keeps the denominator $r$ bounded away from zero. For varying $s$ the dependence on $r$ and the tuple cost remain explicit in (2). Equation (1) transfers a deficit present at the smaller threshold. Its use to restrict a Ramsey growth rate requires evidence of a deficit gap, or a separate estimate of $J$. Neither follows from (1) alone.
