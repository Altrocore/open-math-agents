# Almost-spanning clique packings under local edge dependence

Suppose the edges of $K_n$ are randomly colored and every edge has probability at least $w$ of a specified color, where $0<w<1$ is fixed. Let $\Gamma$ be an undirected graph on the $\binom n2$ edge indicators for that color. Assume that each indicator is independent of the **joint vector** of the indicators at all its nonneighbors, excluding itself. Write
$$
 B_n=\frac{1}{\binom n2}\sum_e(1+\deg_\Gamma(e)).
$$
Assume $B_n=n^{o(1)}$. Marginals may vary by edge, and individual dependency degrees may be large.

**Theorem.** Fix $0<\epsilon<2$, put $\epsilon_0=\min(\epsilon,1)$ and $\gamma=\epsilon_0/32$, and let
$$
 r=\lfloor(2-\epsilon)\log_{1/w}n\rfloor,\qquad
 m=\lfloor n^{1-\gamma}\rfloor .
$$
With probability tending to one, **every** $m$-vertex subset contains a clique of the specified color of order $r$. Consequently every inclusion-maximal packing of vertex-disjoint cliques of this order and color leaves fewer than $m$ vertices. If a red–blue coloring gives both colors marginal probability at least $w$ on every edge, both conclusions hold simultaneously for the two colors. The two packings can be chosen separately.

For any fixed $m$-set and specified color the failure probability is at most $\exp[-n^{2-5\gamma}/64]$ for all sufficiently large $n$. The coefficient $2$ in the clique size is best possible. With independent Bernoulli-$w$ edges, the expected number of cliques of order $\lceil(2+\epsilon)\log_{1/w}n\rceil$ tends to zero by the first moment. In particular, for fair red–blue marginals and $n\ge(\sqrt 2+\eta)^k$ with fixed $\eta>0$, choose $\epsilon>0$ small enough that $r\ge k$ eventually. The theorem bounds the success probability of such a locally dependent random construction of a $K_k$-avoiding coloring. The deterministic Ramsey threshold still depends on the existence of even a single coloring.

## Selecting candidate cliques

It suffices to use $\epsilon=\epsilon_0$, since a larger clique contains one of every smaller positive order. Fix an $m$-set $W$, let $M=\binom m2$, and let $B_W$ be the mean closed degree in $\Gamma$ restricted to the edges of $W$. Uniformly in $W$,
$$
  B_W\le B_n\binom n2/M\le n^{2\gamma+o(1)}.
$$
A uniform $r$-set of $W$ contains any specified $v$ vertices with probability at most $(r/m)^v$. An adjacent pair of distinct edge indicators in $\Gamma$ uses at least three vertices of $W$. Thus the chance that a candidate contains such a pair is at most $M B_W(r/m)^3\le n^{-1+3\gamma+o(1)}$. The expected sum of the restricted closed degrees of its edge indicators is exactly $\binom r2 B_W$. Retain the candidates containing no dependency pair and having degree sum at most $K=4\binom r2B_W$. By Markov's inequality their total mass under the uniform law is at least $1/2$ for all large $n$. Write $b=1/\binom mr$ for each candidate's original mass.

For a retained candidate $U$, write $F_U$ for the graph on $W$ whose edges are the union of the restricted closed dependency neighborhoods of all edges of $U$. It has at most $K$ edges. For a second candidate $V$ with $F_U[V]$ nonempty, write $v,h,s$ for the number of nonisolated vertices, maximum matching size, and edge count of $F_U[V]$. Then $2\le v\le r$, $1\le h\le v/2$, and
$$
 s\le\min\!\left\{\binom v2,rh\right\}.
$$
Indeed, give the vertices of $V$ distinct residues modulo $r$ and group each edge by the sum of its endpoint residues. Each of the $r$ classes is a matching. Also a maximum matching and one incident edge for each unmatched nonisolated vertex form an edge cover with $v-h$ edges. The unmatched vertices are pairwise nonadjacent. There are at most $K^{v-h}$ ordered lists of this many edges in $F_U$. Counting lists with $v$ endpoints and requiring all endpoints to lie in $V$ gives the bound $K^{v-h}(r/m)^v$ on the total candidate mass for these $v,h$.

## The weighted overlap sum

Put $\xi=\ln(1/w)$. The preceding count, even allowing all second candidates, gives
$$
 \sum_{\substack{V\ \mathrm{retained}\\s=|E(F_U[V])|>0}} b\,w^{-s}
 \le \sum_{v=2}^r\sum_{h=1}^{\lfloor v/2\rfloor}
       K^{v-h}(r/m)^v\exp\!\left[\xi\min\!\left\{\binom v2,rh\right\}\right].
 \tag{1}
$$
Here $K\le n^{2\gamma+o(1)}$ and $r/m\le n^{-1+\gamma+o(1)}$. For $v\le\lceil9/\epsilon_0\rceil$, the factor $\exp[\xi\binom v2]$ is bounded independently of $n$. A summand is then at most $n^{-(1-3\gamma)v-2\gamma h+o(1)}\le n^{-2+4\gamma+o(1)}$. For larger $v$, use $\xi r\le(2-\epsilon_0)\ln n$. The exponent of $n$ for each summand is at most
$$
  (-1+3\gamma+o(1))v+(2-\epsilon_0-2\gamma)h
  \le (-\epsilon_0/2+2\gamma+o(1))v\le-\epsilon_0 v/3.
$$
The errors in the coefficients are uniform in $U,v,h$. The large-$v$ summands are each at most $n^{-3}$. With $O((\ln n)^2)$ summands, (1) is at most $\rho=n^{-2+5\gamma}$ for all large $n$.

## From overlaps to simultaneous containment

Apply the clean-witness lower-tail lemma to the edge sets of the retained candidates. Each has no internal dependency pair. Their weights sum to at least $1/2$, and (1) bounds every row, including its diagonal. The lemma gives probability at most $\exp[-1/(64\rho)]$ that none is successful. Its hypotheses use exactly the singleton-versus-joint-vector independence assumed here. In particular the lemma accounts for correlations between events on overlapping candidates. [Proof of the clean-witness lower-tail lemma](CLEAN_WITNESS_TAIL.md)

There are at most $2^n$ choices for $W$. Since $2-5\gamma>1$, the union bound still tends to zero, including a factor two for both colors. If a packing left at least $m$ vertices, an $m$-set in its complement would supply another disjoint clique. This proves the maximal-packing claim.

There is also a chromatic-number consequence. If every edge is absent with probability at least $w$ in a random graph with the given dependencies, use a different vertex color on each independent $r$-set of a maximal packing and a fresh color on each leftover vertex. This gives $\chi(G)\le n/r+m$. For each fixed $\delta>0$, choosing $\epsilon$ sufficiently small implies $\chi(G)\le(1+\delta)n/(2\log_{1/w} n)$ with probability tending to one. [Lean certificate for the two-range overlap algebra](EdgeNoiseTail.lean)

## Relation to earlier bounds

A second estimate also recovers the logarithm-of-logarithm correction and the sharp loss as the average degree of the dependency graph grows. A signed construction attains the bound for a specified color. [Second-order threshold](DEPENDENT_CLIQUE_THRESHOLD.md) · [Matching example](DEPENDENT_CLIQUE_EXAMPLE.md)

Brody and Sanchez proved that homogeneous edge marginal $p\in(0,1/4)$ and maximum dependence $d=n^{o(1)}$ guarantee a clique of order $(1-o(1))\log_{1/p}n$. Their Theorem 17 also treats growing $d$ and varying $p$. [Brody and Sanchez, Theorem 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol040-approx-random2015/LIPIcs.APPROX-RANDOM.2015.606/LIPIcs.APPROX-RANDOM.2015.606.pdf)

Fox announced the leading coefficient $2$ in an overlapping model in which the exceptions to independence for each edge form a bounded-degree graph on the original vertices. That condition can allow a linear number of exceptional edges. Here the hypothesis controls the mean number of exceptions per edge and allows individual exception graphs with high vertex degrees. [Fox, Stanford talk on joint work with Conlon, Pham and Yepremyan](https://statistics.stanford.edu/events/independence-random-graph-models) · [Description of the exception graphs in Section 6](https://arxiv.org/html/2412.21194v1#S6)

Brody, Devlin, Dudeja and Rivkin give a subgraph-containment estimate $10\Phi(H)$ that applies to growing $H$. For $H=K_r$, fixed $p\in(0,1)$ and $d=n^{o(1)}$, their formula already guarantees one clique when $r\le(2-\epsilon)\ln n/\ln(1+1/p)$. Indeed a subgraph with $v$ nonisolated vertices has an edge cover of size at most $v$. Summing its edge weights over all subgraphs on a fixed support gives at most $(1+1/p)^{\binom v2}$. Thus their sum is at most
$$
 \sum_{v=2}^r (20r^2(d+1)/n)^v(1+1/p)^{\binom v2}=o(1)
$$
in this range. Here $d\binom r2r/n=o(1)$ as required by their theorem. Their displayed error bound includes a single-edge summand of at least order $n^{-2}$, so it does not by itself give the exponential tail used for simultaneous containment here. The question they identify about the clique upper bound concerns how large positive correlations can make the largest clique. Their Problem 12 concerns sparse thresholds for fixed subgraphs. [Brody, Devlin, Dudeja and Rivkin, Proposition 1, Theorem 7 and Section 7](https://arxiv.org/html/2405.09489v1)
