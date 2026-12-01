# Edge edits needed to turn a graphon sample into a Ramsey avoider

Fix a symmetric measurable $W:[0,1]^2\to[0,1]$. In $G(n,W)$ the labels are independent uniform points. Given the labels, each pair is independently red with probability $W(x,y)$ and blue otherwise. Let $\mathcal R_k(n)$ consist of all colorings of $K_n$ with no monochromatic $K_k$. Write $d(G,\mathcal R_k(n))$ for the minimum number of pair colors that must change, taking the value $+\infty$ if the family is empty.

**Theorem.** For every fixed $W$ and $b>\sqrt2$, put $n=\lfloor b^k\rfloor$. There are $c_1,c_2>0$ depending on $W,b$ such that, for all sufficiently large $k$,
$$
\Pr\!\left[d(G(n,W),\mathcal R_k(n))\ge c_1 n^2/k\right]\ge1-e^{-c_2n}.
$$
If either color can have arbitrarily small mean density on positive-measure squares (the color may vary with the square), the lower bound strengthens to $c_1n^2$.

Above $\sqrt2$ this improves the $n^{2-\kappa}$ edit budget for each fixed $\kappa>0$. The earlier bound also applies below $\sqrt2$ when a particular graphon's occurrence threshold is smaller. [Packing at the graphon-specific threshold](GRAPHON_CLIQUE_PACKING_RATE.md#simultaneous-edge-recolorings)

We count monochromatic cliques of size $\ell>k$ and control how much of their weight uses each edge. Counting through a prescribed edge and discarding edges with excessive load goes back to [Krivelevich, Sudakov, Vu and Wormald, Lemma 2.2](https://users.monash.edu.au/~nwormald/papers/indept.pdf#page=3). The [fair-graph argument](AVOIDANCE_ENTROPY.md#the-cost-of-destroying-every-k-clique) uses the same fact that an $\ell$-clique costs several edits. Here the edge probabilities in that count depend on the sampled labels.

## Sparse squares and bounded squares

Put $a=\log b$, using natural logarithms. By the Erdős–Szemerédi density theorem, for some $d>0$ every sufficiently large $m$-vertex graph of edge density at most $d$ has a clique or independent set of size at least $(2/a)\log m$. Suppose some fixed square $A^2$, with $|A|>0$, has mean density at most $d/8$ in one color. With failure probability $e^{-\Omega(n)}$, at least $|A|n/2$ labels land in $A$ and their sampled sparse-color density is at most $d/4$. Indeed, the count has a binomial tail. Conditional on its $m$ memberships, changing a single label alters that density by at most $2/m$ and changing one independent uniform edge draw alters it by at most $1/\binom m2$. The bounded-differences inequality applies with squared constants summing to $O(1/m)$. After $c n^2$ arbitrary recolorings, for $c>0$ small enough, this set still has density at most $d$. Since $m=\Theta(n)$, it still contains a monochromatic $K_k$. This proves the quadratic conclusion. [Erdős and Szemerédi, *On a Ramsey type theorem*, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf#page=2)

It remains to treat the case in which both colors have mean density bounded below by some $d_0>0$ on every positive-measure square. There is a measurable $E$ of positive measure and an $\eta>0$ with $\eta\le W\le1-\eta$ almost everywhere on $E^2$. Here is a proof. Choose $\eta>0$ and an integer $r$ with $\eta+1/r<d_0$, and let $D$ indicate pairs with $\min(W,1-W)<\eta$. If $D$ has positive clique density at order $R(r,r)$, choose such a tuple of distinct points with every off-diagonal pair a Lebesgue point of $W$. Finite Ramsey yields $r$ points where one color has all pair probabilities below $\eta$. Take disjoint intervals of the same small radius around the $r$ points. By differentiation the mean of this color on the square of their union is at most $\eta+1/r+o(1)$, contradicting the lower bound. Thus $D$ has zero clique density at some order $s$. Such a zero-one kernel has a positive-measure independent set. Induct on $s$, using the entire space if the edge density is zero. Otherwise Fubini gives a vertex with a positive-measure neighborhood of zero $(s-1)$-clique density, to which induction applies. That independent set supplies $E$. All square means here use the normalized restriction of Lebesgue measure.

## Choosing the oversized cliques

Choose a constant $\sigma>1$ close enough to one, a small $0<u<\eta/2$, and then a small $D_0>0$ so that
$$
\ell=\lfloor\sigma k\rfloor,\qquad
K=\log(2/\eta),\qquad
c_*=\tfrac12\log(1/(1/2-u))+K\sqrt{D_0/2}<a/\sigma .
\tag{1}
$$
This is possible because $a>(\log2)/2$. Choose a fixed integer $r>4/D_0$. In $E$ take $R(r,r)$ distinct density points with all pairs Lebesgue points of the indicator $\mathbf1_{\{W\ge1/2\}}$. Color the pairs by that indicator. Around the $r$ points from a monochromatic clique, take small disjoint intervals intersected with $E$, producing cells $A_1,\ldots,A_r$. In the chosen color $U\in\{W,1-W\}$, each cross rectangle has $U<1/2$ on a fraction at most $\delta$, where $\delta>0$ can be chosen arbitrarily small after $r$. Throughout the square of the union, $U\ge\eta$ almost everywhere.

Except with probability $e^{-\Omega(n)}$, every cell has $N_i\ge\alpha n$ sampled vertices for some fixed $\alpha>0$, and the empirical bad-pair fractions are at most $2\delta$ in every cross rectangle. Conditional on cell memberships, a label in cell $i$ changes its bad fraction against cell $j$ by at most $1/N_i$, so bounded differences proves this assertion for the finitely many rectangles. Fix such labels. Take fixed quotas $k_i\in\{\lfloor\ell/r\rfloor,\lceil\ell/r\rceil\}$ summing to $\ell$. Sample independent uniform $k_i$-subsets in the cells. Call a pair bad if it is internal to a cell or it is a cross pair with $U<1/2$. There are at most $\ell^2/(2r)+O(\ell)$ internal pairs, and the expected number of bad cross pairs is at most $\delta\ell^2$. Taking $\delta<D_0/8$, Markov's inequality shows that with probability at least $1/2$ the total is at most $D_0\ell^2$. Denote by $\nu$ the law of the candidate $T$ conditional on this last event. For every prescribed vertex set $J$, sampling without replacement gives
$$
\nu\{T\supseteq J\}\le2z^{|J|},\qquad z=\ell/(\alpha n).
\tag{2}
$$

On the union of the cells consider independent target-color edges with probabilities $r_e=p_e-u$, where $p_e$ is the value of $U$ at that pair of labels. Thus $r_e\ge\eta/2$ on all pairs and $r_e\ge1/2-u$ on good ones. Write $P_I=\prod_{e\in\binom I2}r_e$. For any $I\subseteq T$ with $j$ vertices,
$$
\log(1/P_I)\le K\binom j2,\qquad
\log(1/P_I)\le\tfrac12\log(1/(1/2-u))j^2+
K\min\{j^2/2,D_0\ell^2\}\le c_* j\ell .
\tag{3}
$$
The last bound uses $j\le\ell$ and the geometric mean of the two bounds on the bad pairs.

## Controlling the load on a prescribed edge

Give each realized target-color clique $T$ weight $\nu(T)/P_T$. The total weight $X$ has mean one. For a fixed pair $e$, let $X_e$ be the total weight using it. This vanishes when $e$ is absent. Write $\pi_e=\nu\{T:e\subseteq T\}$. Conditional on $e$ being present, $\mu_e=\mathbb E[X_e\mid e]=\pi_e/r_e\le m_*$, where $m_*=4z^2/\eta$ by (2). We claim uniformly in $e$ that
$$
\operatorname{Var}(X_e\mid e)\le m_*^2 e^{-\Omega(k)} .
\tag{4}
$$

For two candidates containing $e$, set $I=T\cap T'$. Under the conditioning the covariance of their normalized clique indicators $\mathbf1_{\{T\text{ clique}\}}/P_T$ and $\mathbf1_{\{T'\text{ clique}\}}/P_{T'}$ equals $r_e^{-2}(r_e/P_I-1)$. This is zero when their only common vertices are the endpoints of $e$, and is at most $r_e^{-2}/P_I$ otherwise. For a fixed first candidate and $j=i+2$ common vertices, the second candidate must contain $e$ and one of $\binom{\ell-2}{i}$ choices of additional vertices. Summing (2) and (3) yields
$$
\operatorname{Var}(X_e\mid e)\le
\frac{2\pi_e z^2}{r_e^2}
\sum_{i=1}^{\ell-2}\binom{\ell-2}{i} z^i
\exp\!\left(\min\!\left\{ K\binom{i+2}{2},\,c_*(i+2)\ell\right\}\right).
$$
The prefactor is at most a constant times $m_*^2$. For each fixed $i\ge1$ the summand is at most $\exp[-iak+O_i(\log k)]$. Choose $i_0$ so large that $c_*(1+2/i_0)<a/\sigma$. For $i\ge i_0$ use $\binom{\ell-2}{i}\le\ell^i$ and the second cost bound. The summand is at most $(\ell z\exp[c_*(1+2/i_0)\ell])^i\le e^{-\Omega(k)i}$. This proves (4), including the identical-candidate term.

Discard each realized clique touching any edge of load $X_e>2m_*$. On this event $X_e\le2(X_e-\mu_e)^2/m_*$. Conditional on $e$ being present, (4) gives expected discarded load at this edge at most $2m_*e^{-\Omega(k)}$. Counting a discarded clique more than once only increases this bound. Summing over all pairs costs $O(n^2m_*e^{-\Omega(k)})=o(1)$. The expected retained weight is therefore at least $1-o(1)$, and each edge supports retained weight at most $2m_*$ in every realization.

Let $T_k$ be the fewest target-color edges whose deletion kills every target-color $K_k$ in the cell union. Each retained $\ell$-clique must lose at least $\ell-k+1$ edges: removing one endpoint of each lost edge leaves a clique of size at least $\ell$ minus the number of lost edges. Count the lost edges in all retained cliques with their weights to get
$$
2m_*\,\mathbb E_{\boldsymbol r}T_k\ge(\ell-k+1)(1-o(1)).
$$
In particular $\mathbb E_{\boldsymbol r}T_k\ge c_3n^2/k$ for a fixed $c_3>0$. All bounds are uniform over labels meeting the fixed cell tests.

## Returning to the sampled probabilities

For these labels let $B=\{T_k\le h\}$ under the original independent probabilities $\boldsymbol p$, taking $h=c_3n^2/(2k)$. When $\Pr_{\boldsymbol p}(B)>0$, reveal the target-color indicators successively under the law conditioned on $B$, with conditional probabilities $q_e$ given the past. The relative entropy chain rule gives
$$
-\log\Pr_{\boldsymbol p}(B)=\sum_e\mathbb E\,D_{\rm KL}({\rm Ber}(q_e)\,\|\,{\rm Ber}(p_e)).
$$
Couple this conditioned process to the independent probabilities $\boldsymbol r$ using one fresh uniform random variable per edge and the two thresholds $q_e,r_e$. Deleting from the $\boldsymbol r$ graph every edge absent in the conditioned graph costs in expectation $\sum_e\mathbb E(r_e-q_e)_+$. The remaining graph is a subgraph of one from which at most $h$ further deletions suffice. Hence $\mathbb E_{\boldsymbol r}T_k\le h+\sum_e\mathbb E(r_e-q_e)_+$. The binary entropy inequality $D_{\rm KL}({\rm Ber}(q)\|{\rm Ber}(p))\ge2(p-q)^2$ follows from the second derivative $1/(q(1-q))\ge4$ and equality with zero first derivative at $q=p$. With $r=p-u$ this gives $D_{\rm KL}\ge8u(r-q)_+$, since $(u+v)^2\ge4uv$ for $v\ge0$. Thus
$$
\Pr_{\boldsymbol p}(T_k\le h)\le
\exp[-8u(\mathbb E_{\boldsymbol r}T_k-h)]\le\exp[-\Omega(n^2/k)] .
$$
The same bound is immediate if $\Pr_{\boldsymbol p}(B)=0$. Any recoloring into $\mathcal R_k(n)$ must delete at least $T_k$ original target-color edges in the cell union. Combining the conditional estimate with the exceptional-label bound proves the theorem.

The order $n^2/k$ is best possible for the step that destroys one specified color: partition the vertices into $k-1$ almost equal parts and delete that color's internal edges. The edit distance to a coloring avoiding both colors could be larger. The argument gives no new bound on $R(k,k)$ itself.
