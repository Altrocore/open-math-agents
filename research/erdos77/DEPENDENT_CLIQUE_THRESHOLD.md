# The second-order clique threshold with locally dependent edges

Fix $0<w<1$ and $0<\eta<1$. On $n$ vertices let the edge indicators have marginal probabilities at least $w$. Suppose each indicator is independent of the joint vector of its nonneighbors in a dependency graph of average closed degree $B\le n^{1-\eta}$. Write $\xi=\ln(1/w)$. There is a constant $D_w$ such that, for all large $n$, a clique of order
$$
 r=\left\lfloor\frac{2\ln n-\ln B-2\ln\ln n}{\xi}-D_w\right\rfloor                   \tag{1}
$$
is absent with probability at most $\exp[-c_{w,\eta}n^2/(B r^4)]$, for a positive constant $c_{w,\eta}$. Both colors satisfy the conclusion in a fair red–blue coloring. For $0<w\le1/2$ a matching construction attains (1) up to an additive constant in a specified color, including the loss $\ln B/\xi$ for growing $B$. Its opposite color can have larger cliques. When $B=O(1)$ the two leading terms agree with the independent random graph. [Matching construction](DEPENDENT_CLIQUE_EXAMPLE.md) · [Bollobás and Erdős, *Cliques in random graphs*](https://combinatorica.hu/~p_erdos/1976-05.pdf) · [Previous bounds for local dependence](DEPENDENT_RANDOM_CLIQUES.md#relation-to-earlier-bounds)

For fair marginals and bounded $B$, this yields a restriction directly at the known Ramsey lower-bound order. Once $n\ge C k2^{k/2}$ for a sufficiently large constant depending on the bound on $B$, such random colorings contain a monochromatic $K_k$ with probability tending to one. For example $n=k^2 2^{k/2}$ already exceeds this order. A very rare successful realization of a random model can still witness a deterministic Ramsey lower bound.

More generally, take any sequence of orders with $\ln n/k\to a>\tfrac12\ln2$. If a fair random construction avoids monochromatic $K_k$ with probability at least $\exp[-\exp(o(k))]$, then every sequence of its dependency graphs satisfies
$$
            \liminf\frac{\ln B}{k}\ge\min\{a,\,2a-\ln2\}.
$$
Indeed, on a subsequence violating this inequality by a fixed margin, $B\le n^{1-\eta}$ for a fixed $\eta>0$ and (1) exceeds $k$ by a fixed positive fraction. The upper probability bound there is $\exp[-\exp(\Omega(k))]$. This argument applies to each qualifying sequence of true or near-maximum Ramsey orders, without choosing growth records.

## Counting sets inside a dependency neighborhood

As in the [clique-packing proof](DEPENDENT_RANDOM_CLIQUES.md), start with a uniform $r$-vertex candidate. Its chance of containing a dependent pair of edges is $O(Br^3/n)=o(1)$, and its expected sum of closed degrees is $\binom r2 B$. Retain candidates with no internal dependency and sum of degrees at most $K=4\binom r2 B$, keeping at least half of the original mass. Fix any retained candidate. The union of its closed dependency neighborhoods is an ordinary graph $F$ on the host vertices with at most $K$ edges, supported on a set $T$ of at most $2K$ vertices.

For a second candidate $V$, let $v$ count the nonisolated vertices of $F[V]$. Its contribution to the weighted overlap bound includes the factor $w^{-e(F[V])}$. For any $v$-set of endpoints, the probability that $V$ contains them all is at most $(r/n)^v$. We may include every $v$-set in $T$ for an upper bound. Set $g(x,y)=1$ on edges of $F$ and $g(x,y)=w$ on other distinct pairs. For $v\ge3$,
$$
 \sum_{\substack{S\subseteq T\\ |S|=v}} \prod_{\{x,y\}\subset S}g(x,y)
 \ \le\ \frac{(2K+4K^2 w^{v-1})^{v/2}}{v!}.                          \tag{2}
$$
To prove this, fix an injective ordered tuple of $v$ vertices and take a uniform Hamilton cycle on its positions. Each pair belongs to the cycle with probability $2/(v-1)$. By Jensen's inequality the product over all pairs is at most the average over cycles of the product of $g(x,y)^{(v-1)/2}$ on the cycle edges. Put these latter weights into a symmetric matrix $A$ on $T$ with zero diagonal. Sum over tuples and allow repeated vertices on the right. For every cycle the new sum is $\operatorname{tr}(A^v)$. Its real eigenvalues satisfy $\sum_i\lambda_i^v\le\sum_i|\lambda_i|^v\le(\sum_i\lambda_i^2)^{v/2}$. The sum of squared matrix entries is at most $2K+|T|^2 w^{v-1}$. Dividing by $v!$ proves (2), also for odd $v$.

Consequently the total weighted mass for each $v\ge3$ is at most
$$
 \left[\frac{e r}{nv}\left(\sqrt{2K}\,w^{-(v-1)/2}+2K\right)\right]^v.       \tag{3}
$$
Indeed $w^{-e(F[S])}=w^{-\binom v2}\prod_{\{x,y\}\subset S}g(x,y)$. Apply (2), $v!\ge(v/e)^v$, and $\sqrt{x+y}\le\sqrt x+\sqrt y$.

## Controlling small and large overlaps

For any chosen constant $C_w$ we can take $D_w$ large enough in (1) that $n\ge C_w r\sqrt B\,w^{-r/2}$, since $r\le 2\ln n/\xi$. Also $r\ge(\ln n)/(2\xi)$ eventually, by the upper bound on $B$.

* For bounded $2\le v<v_0$, the nonisolated vertices are covered by at most $v-1$ edges of $F$. The number of possible endpoint sets is $O_{v_0}(K^{v-1})$, by listing such edges. Their mass is at most $O_{w,v_0}(K^{v-1}(r/n)^v)$. Since $Kr/n=o(1)$, summing gives $O_{w,v_0}(K r^2/n^2)$.
* For $v_0\le v\le r/2$, the bracket in (3) is at most $O_w(r^3)(n^{-1/2}B^{1/4}+B/n)$, using $w^{-r/4}\le(n/(C_w r\sqrt B))^{1/2}$. This is at most $n^{-c_\eta}$ for some $c_\eta>0$. Choose $v_0>4/c_\eta$.
* For $r/2\le v\le r$, the bracket is at most $4e/C_w+o(1)$ since $K\le2r^2B$ and $K/n=o(1)$. As $v\ge(\ln n)/(4\xi)$ eventually, choosing $C_w$ large makes (3) at most $n^{-4}$.

The row sum, including its diagonal, is therefore $O_{w,\eta}(Br^4/n^2)$. The retained mass is at least $1/2$. The [clean-witness lower-tail bound](CLEAN_WITNESS_TAIL.md) proves (1) with the stated probability. The packing and chromatic-number conclusions at a fixed fractional decrease in clique size are in the [companion proof](DEPENDENT_RANDOM_CLIQUES.md).

Lean verifies the trace inequality used in (2) for every real square matrix and every integer power at least two. Its proof uses Cauchy–Schwarz and the Frobenius norm. A separate exact enumeration checks (2) through five vertices and the weak independence condition in the six-vertex matching example. The probabilistic and asymptotic steps above have written proofs. [Lean trace theorem](CliqueMoment.lean) · [Exact finite replay](verify_dependent_cliques.py)
