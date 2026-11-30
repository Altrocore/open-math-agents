# Entropy of Ramsey colorings and the probability of joining two random avoiders

Let $M_k=R(k,k)-1$. Write $q_k(n)$ for the probability that a fair independent coloring of $K_n$ avoids monochromatic $K_k$, and $D_k(n)=-\ln q_k(n)$, allowing $+\infty$. Thus $D_k(n)$ is the log ratio of the number of all labeled colorings to the number of valid ones. All logarithms are natural.

**A uniform counting bound.** For $k\to\infty$ suppose $\liminf (\ln n)/k\ge A>(\ln2)/2$. For real $s>1$ define $b(s)=d s-d(d+1)/2$, where $d=\lfloor s\rfloor$. Then

$$
\liminf\frac{k}{\binom n2}D_k(n)
\ \ge\ \sup_{\substack{s>1\\e^{-2A/s}<p<1/2}}
\frac{4p\,b(s)}{s^2}\ln\frac{1-p}{p}>0. \tag{1}
$$

In particular, for every fixed $\delta>0$, if $n\ge2^{(1/2+\delta)k}$, then $q_k(n)\le\exp[-c_\delta n^2/k]$ for all sufficiently large $k$. For the event of **no red $K_k$ alone**, the exponent has order $n^2/k$ on this range, with constants depending on $\delta$. For the two-color event we give an upper probability bound.

## The cost of destroying every $k$-clique

Fix $s,p$ in (1), put $\ell=\lfloor sk\rfloor$, and take $X\sim G(n,p)$. Let $T_k(X)$ be the fewest edges whose deletion destroys every $K_k$. Write $b_{\ell,k}=\binom\ell2-\mathrm{ex}(\ell,K_k)$. We will show

$$
\mathbb E T_k(X)\ge (1-o(1))\,p\,b_{\ell,k}\frac{\binom n2}{\binom\ell2}. \tag{2}
$$

The pair-cover method and the truncation of large rooted clique counts follow Krivelevich, Sudakov, Vu and Wormald, Lemma 2.2. At their near-threshold index $k_0$, Theorem 2.1 gives an exponent of order $n^2/k_0^4$ for fixed edge density. Section 6 conjectures a probability upper bound with exponent of order $n^2/k^2$ for proportionally smaller independent sets at fixed density and discusses the larger cover size $n^2/k$. Alon and Sudakov's Lemma 2.4 gives a closely related estimate for the number of edges from an arbitrary edit set inside a nearly maximum independent set, under their density assumptions. Here we count the number of deletions required inside each larger clique and transfer the expected cost between two densities. [Krivelevich–Sudakov–Vu–Wormald, *On the probability of independent sets in random graphs*](https://users.monash.edu.au/~nwormald/papers/indept.pdf) · [Alon–Sudakov, *Increasing the chromatic number of a random graph*, Lemma 2.4](https://web.math.princeton.edu/~nalon/PDFS/reschrom2.pdf)

Let $Z$ count the $\ell$-cliques and put $\mu=\mathbb EZ$. For each edge position $e$, condition on $e$ being present. The number $Z_e$ of $\ell$-cliques through $e$ has conditional mean $m=\mu\binom\ell2/(p\binom n2)$. For two independent uniform $\ell$-sets containing $e$, let $i$ count the other common vertices. Their joint clique probability, divided by the product of their individual probabilities, is $p^{-i(i+3)/2}$ under the conditioning. For $1\le i\le\ell-2$, the chance of at least $i$ other common vertices is at most $(2\ell^2/n)^i$, by a union bound on fixed $i$-subsets. Consequently

$$
\frac{\operatorname{Var}(Z_e\mid e\text{ present})}{m^2}
\le \sum_{i=1}^{\ell-2}\left(\frac{2\ell^2}{n}p^{-(\ell+1)/2}\right)^i
=O(e^{-c k})
$$

for some $c>0$, since $A>(s/2)\ln(1/p)$. Put $Z_e=0$ when $e$ is absent. Call a position heavy if $Z_e>(1+1/k)m$. On this event $Z_e\le(k^2+k)(Z_e-m)^2/m$. Summing conditional expectations over present edges gives $\mathbb E\sum_{e\text{ heavy}} Z_e=o(\mu)$, using $p\binom n2 m=\binom\ell2\mu$.

Discard every $\ell$-clique that touches a heavy edge. In each remaining clique any edit set destroying all $K_k$ must delete at least $b_{\ell,k}$ edges. Each edge belongs to at most $(1+1/k)m$ remaining cliques. Counting incidences with the edit set gives

$$
T_k(X)(1+1/k)m\ge b_{\ell,k}\left(Z-\sum_{e\text{ heavy}}Z_e\right),
$$

and expectation proves (2). Turán's theorem makes $b_{\ell,k}$ the sum of the internal edge counts in a balanced partition of the $\ell$ vertices into $k-1$ parts. Thus $b_{\ell,k}/k\to b(s)$, including integral $s$ by continuity of the piecewise linear expression. The simpler lower bound $b_{\ell,k}\ge\ell-k+1$ suffices for the order in (1), since deleting one endpoint per removed edge leaves a clique of size at least $\ell$ minus the number of removed edges.

## Coupling two densities

Assume $q_k(n)>0$ and draw $Y$ uniformly among the valid labeled colorings. Expose its edges in a fixed order. Let $t_i$ be the conditional chance that edge $i$ is red given its predecessors. With independent uniform $U_i\in[0,1]$, draw that edge red when $U_i\le t_i$. At the same time form a graph $X_R$ from $U_i\le p$ and a graph $X_B$ from $U_i>1-p$. Each marginal is $G(n,p)$. Every red clique in $X_R$ of size $k$ must lose an edge when restricted to the red edges of $Y$. The corresponding statement holds for the blue edges of $Y$ and $X_B$. Hence the expected total number of disagreements on these two graphs is at least $2\mathbb E T(X)$.

Write $d(t)=t\ln(2t)+(1-t)\ln(2(1-t))$ with $0\ln0=0$. The tangent line to $d$ at $p$, together with symmetry and nonnegativity, gives

$$
d(t)\ge \ln\frac{1-p}{p}\big[(p-t)_++(t-(1-p))_+\big].
$$

The bracket is the conditional expected number of disagreements at this position. By the entropy chain rule, $D_k(n)=\sum_i\mathbb E d(t_i)$, since the conditional law is uniform on a subset of the fair colorings. Thus $D_k(n)\ge 2\ln((1-p)/p)\mathbb E T(X)$. Substituting (2) and $b_{\ell,k}/k\to b(s)$ proves (1), and admissible $p$ exist for $s>1$ sufficiently close to one.

**Gap dependence.** A universal $c>0$ works in $q_k(n)\le\exp[-c\delta^2 n^2/k]$ for $0<\delta\le1$, $n\ge 2^{(1/2+\delta)k}$ and $\delta k/\ln k\to\infty$. Take $s=1+\delta/2$ and $p=2^{-1-\delta/2}$. The logarithm to base two of the ratio inside the geometric sum above is at most $-3\delta k/8+O(\ln k)$, since $(1+\delta/2)^2/2\le1/2+5\delta/8$. The variance bound is therefore $o(k^{-4})$, which still gives the heavy-edge estimate. Moreover $b_{\ell,k}\ge\ell-k+1\ge\delta k/2$, $\ell\le3k/2$, $p\ge2^{-3/2}$, and $\ln((1-p)/p)\ge(\delta/2)\ln 2$. Equations (2) and the coupling give the claim.

**One-color sharpness.** For the event of no red $K_k$, the same argument using only $X_R$ gives half the right side of (1). Conversely, a prescribed balanced partition of $[n]$ into $k-1$ parts has at most $n^2/(2(k-1))+O(n)$ internal pairs. Forcing all those pairs blue ensures that red is $(k-1)$-partite, so the no-red-clique probability is at least $\exp[-O(n^2/k)]$. This proves the order of its exponent for fixed $\delta>0$.

Integrating the deletion estimate over the auxiliary density gives a matching leading constant for the one-color entropy loss when $k=o(\ln n)$. [Integrated inequality and proof](CLIQUE_FREE_ENUMERATION.md)

## A two-block test at every index

For $2\le n\le M_k$, draw two independent uniformly random labeled $k$-avoiding colorings $H_1,H_2$ on $n$ vertices each. Let $P(H_1,H_2)$ be the conditional success probability with fair independent cross edges, and put $J_k(n)=\mathbb E P(H_1,H_2)$. There is a finite squeeze

$$
q_k(2n)\le J_k(n)=\frac{q_k(2n)}{q_k(n)^2}
\le q_k(2n)^{n/(2n-1)}. \tag{3}
$$

The identity follows by conditioning fair internal edges on both blocks being valid. For the upper bound, expose a uniform valid coloring of $K_{2n}$ in a fixed edge order. In each $n$-subset the entropy of its induced coloring is at most the log number of valid $n$-vertex colorings. It is at least the sum over its edges of their conditional entropies given *all* earlier edges, since the induced coloring reveals fewer earlier edges. Average over all $n$-subsets. Each edge occurs with probability $\binom n2/\binom{2n}2$, so $D_k(n)\le\frac{\binom n2}{\binom{2n}2}D_k(2n)$. Substitution gives (3). When $q_k(2n)=0$ the identity gives $J_k(n)=0$ directly.

In particular, whenever $2^{(1/2+\delta)k}\le n\le M_k$, all but an $\exp[-c'_\delta n^2/k]$ fraction of pairs have $P(H_1,H_2)\le\exp[-c'_\delta n^2/k]$, by (1), (3) and Markov's inequality. This applies on every index satisfying the displayed size condition. The bound on the mean permits exceptional individual pairs.

Consequently the following are equivalent.

1. $R(k,k)^{1/k}\to\sqrt2$.
2. For each sufficiently large $k$ there is $n_k\le M_k$ with $\ln(M_k/n_k)=o(k)$ and $-\ln J_k(n_k)=o(n_k^2/k)$.
3. At those near-maximum orders, a fraction at least $\exp[-o(n_k^2/k)]$ of input pairs have conditional success probability at least $\exp[-o(n_k^2/k)]$.

If the root tends to $\sqrt2$, take $n_k=\lfloor2^{k/2}\rfloor$. The expected number of monochromatic $K_k$ in a fair coloring on $2n_k$ is at most $2^{1+3k/2}/k!\to0$, so $J_k(n_k)\to1$ by (3). Conversely, any subsequence with $(\ln M_k)/k\ge(\ln2)/2+\varepsilon$ contradicts condition 2 by (1) and (3). The same fair first moment gives the unconditional lower root $\sqrt2$. Conditions 2 and 3 are equivalent by $0\le P\le1$ and $\Pr(P\ge J_k(n_k)/2)\ge J_k(n_k)/2$.

It also suffices to test conditions 2 or 3 along any increasing sequence $k_i$ with $k_{i+1}/k_i\to1$, since they force the root to approach $\sqrt2$ along that sequence, and monotonicity of $M_k$ fills the gaps. Establishing the required supply of completions near the actual $M_k$ remains open. [Complementary test using individually selected block pairs](RECORD_GLUING_UNEQUAL.md)

## What a construction by partially specified edge colors would require

Suppose a partial coloring on $n\ge\exp(a k)$ vertices, for fixed $a>0$, guarantees $K_k$-avoidance for **every** completion. Completing all free edges in blue makes the fixed red edges into the entire red graph of a Ramsey coloring. The Erdős–Szemerédi density theorem then requires at least $c(a)\binom n2$ fixed red edges for some $c(a)>0$. Completing all free edges in red gives the analogous requirement for the fixed blue edges. Thus each such template covers at most a $2^{-2c(a)\binom n2}$ fraction of the fair colorings. Covering a fraction $\exp[-o(n^2/k)]$ by universally valid templates would require $\exp[\Omega_a(n^2)]$ templates, even when templates overlap. The two-block criterion allows probabilistic constructions for which validity is decided after the remaining edges are drawn. [Erdős and Szemerédi, *On a Ramsey type theorem*](https://combinatorica.hu/~p_erdos/1972-08.pdf)

The deterministic deletion and weighted incidence bounds used above have a Lean proof in the form $\ell-k+1$ for the required number of internal deletions. This is the exact Turán cost for $k\le\ell\le2(k-1)$. The full piecewise cost in (1) uses Turán's theorem. [Lean certificate](CliqueDeletion.lean)

## A one-color edit test for the diagonal root

The upper endpoint can also be constrained using a successful repair of just the red graph. For $G\sim G(n,1/2)$, put $M=\binom n2$ and let $T_k(G)$ count the fewest red edges that must be removed to destroy every red $K_k$. No condition is placed on the resulting blue graph. Suppose for each large $k$ there is some $n=n_k\le M_k$ with $\ln(M_k/n)=o(k)$ such that
$$
 \Pr\!\left[T_k(G)\le(u+o(1))\frac M{2k}\right]\ge\exp[-o(M/k)].
 \tag{4}
$$
Here $0\le u\le1$ is fixed. Write $A=\limsup (\ln M_k)/k$ and $s_*=2A/\ln2$. Then
$$
               u\ \ge\ f(s_*),\qquad
 f(s)=\frac{2}{s^2}\left(\lfloor s\rfloor s-\frac{\lfloor s\rfloor(\lfloor s\rfloor+1)}2\right)
 \quad(s\ge1).                                                   \tag{5}
$$
In particular (4) with $u=0$ is **equivalent** to $R(k,k)^{1/k}\to\sqrt2$. For $0\le u\le1/2$ it gives the numerical bound
$$
       \limsup R(k,k)^{1/k}\le 2^{1/(1+\sqrt{1-2u})}.
$$
The test may be restricted to an increasing sequence with consecutive index ratios tending to one. This would permit an algorithm to prove the upper endpoint by providing sufficiently inexpensive red-only repairs at the true near-extremal orders. Such repairs have not been constructed.

To prove (5), take indices on which $(\ln n)/k\to A$ and fix $1<s<s_*$ and $e^{-2A/s}<p<1/2$. Draw $Y$ from the fair graph conditioned on the event in (4), and couple it to $X\sim G(n,p)$ by the same sequential uniforms as above. Deleting $E(X)\setminus E(Y)$ and then the red edges of any successful repair of $Y$ destroys every $K_k$ in $X$. Thus
$$
 \mathbb E T_k(X)\le \sum_i\mathbb E(p-t_i)_+ +(u+o(1))M/(2k).
$$
The entropy chain rule and its tangent bound make the sum $o(M/k)$ under the probability hypothesis. The clique-cover estimate (2) gives $u\ge 4p b(s)/s^2$. Let $p$ increase to $1/2$ and $s$ increase to $s_*$. The fair first moment supplies the unconditional $s_*\ge1$ and the case $s_*=1$ is immediate. The function $f$ is continuous, strictly increasing on $[1,\infty)$ and satisfies $f(2)=1/2$. Inverting $f(s)=2(s-1)/s^2$ for $1\le s\le2$ gives the numerical formula. If the root tends to $\sqrt2$, the choice $n=\lfloor2^{k/2}\rfloor$ has $T_k(G)=0$ with probability tending to one by the first moment, so (4) holds at $u=0$. Monotonicity fills multiplicatively small gaps in the test indices.

There is a limitation on using a library of predetermined repair targets in (4). Every red-$K_k$-free graph $H$ is missing at least $(1-o(1))M/k$ edges by Turán's theorem at these exponential orders. Forcing the surviving red graph to lie in $H$ requires deleting all red edges outside it. Their count has distribution $\operatorname{Bin}(M-e(H),1/2)$. For any fixed $u<1$, a Chernoff bound gives probability at most $\exp[-c_u M/k]$ of meeting the repair budget in (4). Even the union of $\exp[o(M/k)]$ prescribed targets is insufficient. In particular this applies to all $(k-1)$-partitions on the labeled vertices, of which there are at most $(k-1)^n$. If the targets also avoid blue $K_k$, the density theorem above increases the number of missing edges to $\Omega(M)$, so even a library of size $\exp[o(M)]$ is insufficient. All relabelings and induced $n$-vertex restrictions of a single Ramsey coloring on $\exp[O(k)]$ vertices form a library of size at most $\exp[O(nk)]$. Thus a search based solely on one published extremizer cannot supply the required repair probability by relabeling and restriction.
