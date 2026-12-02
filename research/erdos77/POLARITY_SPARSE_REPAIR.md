# A priority repair above the blue-clique threshold

Let $p=k-1$ and sample the ordered binary polarity graph on $N$ positions. Its independent labels $(a_i,b_i)$ are uniform subject to $a_i\in\mathbb F_2^p\setminus\{0\}$ and $b_i(a_i)=1$. For $i<j$ the edge is blue if $b_j(a_i)=1$ and red otherwise. Write
$$
T_k=\frac{k2^{k/2}}{e\sqrt2}.
$$
The original graph has no red $K_k$ by the rank of its triangular pairing matrix on any red clique. Its original blue-clique threshold has leading order $T_k$. [Bradač's ordered model](https://arxiv.org/html/2605.28793v3#S3) · [Leading-constant threshold](POLARITY_LEADING_CONSTANT.md)

**Theorem.** If $N/T_k\to B$ for a fixed $0<B<\sqrt2$, then with probability tending to one the sample admits a recoloring of blue edges to red that avoids $K_k$ in both colors. The randomized procedure below succeeds with probability tending to one over both the sample and its own randomness.

Fix $\gamma$ with
$$
\max(0,4\ln B)<\gamma<2.
$$
Such a number exists because $B<\sqrt2$. Give the vertices independent fair bits and give each edge an independent uniform priority in $[0,1]$. Put $q=\gamma/k$. Call a pair generic if its two first vectors are distinct and its two covectors are distinct. Each original blue $K_k$ selects its minimum-priority generic edge that crosses the cut, provided this minimum is at most $q$. Recolor the union of the selected edges. Ties have probability zero.

## Pattern probabilities and conditioned endpoints

Put $m=\binom{k}{2}$. For every fixed red–blue pattern on a prescribed $k$-set, the probability of that pattern is at most
$$
2^{-m+O((\log k)^2)}. \tag{1}
$$
Expose its labels in order. If the previous first-vector span has rank $r$ and the new vector increases the rank, the desired covector evaluations on the prior span cost at most $2^{-r}$ conditional on the diagonal. If the rank stays constant, consistency determines at most one functional on the prior span. The new vector must take value one under it, so there are at most $2^{r-1}$ choices at positive rank. The prescribed functional then has probability $2^{1-r}$ conditional on the diagonal. Thus a rank-preserving step costs at most $(2^p-1)^{-1}$. For a schedule with $h$ rank-preserving steps the resulting upper bound is
$$
2^{-\binom{k-h}{2}}(2^p-1)^{-h}
=(1-2^{-p})^{-h}2^{-m-\binom h2}.
$$
There are at most $k^h$ such schedules. Summing gives (1), uniformly over patterns.

The same calculation controls the rank on all original blue cliques at once. In (1), restricting the sum to $h\ge D=\lceil4\sqrt k\rceil$ gives at most $2^{-m-4k+o(k)}$, since $h\log_2 k-\binom h2\le-h^2/4$ there for large $k$. By Stirling,
$$
\binom Nk 2^{-m}=B^k e^{o(k)}. \tag{2}
$$
A union bound excludes such a deficit with probability tending to one. Reversing the order and interchanging vectors and covectors gives the same bound for the second-coordinate lists. On this event each original blue $K_k$ has $O(k)$ nongeneric pairs. Indeed each list of rank at least $k-D$ has at most $D$ occurrences in excess of its number of distinct labels. This yields at most $\binom{D+1}{2}$ equal pairs.

For a **fixed generic pair of labels**, the conditional probability that a specified $k$-set containing its two positions is blue is at most
$$
8\,2^{-m+O((\log k)^2)}. \tag{3}
$$
To see this, two ordered generic label pairs with the same matrix of four pairings belong to one orbit of the invertible linear maps of $\mathbb F_2^p$, acting dually on covectors. The map between the two first-vector spans intertwines the maps to $\mathbb F_2^2$ specified by the ordered covectors. Extend it on the kernels, then on lifts of the remaining image directions. This gives an invertible map of the full space because both ordered covector lists are independent. Each possible generic orbit has unconditioned probability at least $1/8$ for large $k$. The first vectors are independent with probability $1-o(1)$. Given them, the two off-diagonal matrix entries are independently fair, as each involves a different covector evaluated at the other independent vector. Conditional on those entries, the chance of equality of the two covectors is at most $2^{-(p-2)}$. Finally, invariance makes the conditional clique probability constant on each orbit. Bounding it by the unconditioned probability divided by the orbit mass and applying (1) proves (3).

## Eliminating the original blue cliques

Condition on the labels of a prescribed original blue $K_k$ with at most $C_0k$ nongeneric pairs, for a fixed $C_0$. If $X$ of its vertices carry the first bit, at least $X(k-X)-C_0k$ crossing pairs are generic. The clique survives only if all these priorities exceed $q$, an event of conditional probability at most
$$
\exp\left(-\frac{\gamma k}{4}+\frac{\gamma(X-k/2)^2}{k}+C_0\gamma\right).
$$
Here $X$ has the binomial law with parameters $k,1/2$. Its Hoeffding tail gives $\mathbb E\exp[\gamma(X-k/2)^2/k]\le1+2\gamma/(2-\gamma)$. For example, integrate the tail $\Pr[(X-k/2)^2/k>u]\le2e^{-2u}$ against $\gamma e^{\gamma u}$. The probability that some such original blue clique survives is at most
$$
\binom Nk 2^{-m+O((\log k)^2)}\,O_\gamma(e^{-\gamma k/4})
=\exp[(\ln B-\gamma/4)k+o(k)]=o(1).
$$
The rank bound handles all other original blue cliques. Changing blue edges to red cannot create a blue clique, so the output avoids blue $K_k$ with high probability.

## Avoiding red cliques created by several flips

Call the event that every original blue clique has at most $C_0k$ nongeneric pairs $\mathcal G$. Its probability tends to one by the rank bound. We bound the probability of a red $K_k$ occurring together with $\mathcal G$.

Fix a candidate red $k$-set $S$. If it becomes red, its set of original blue edges is nonempty and all of them are generic and cross the cut. Let $e$ be the one with greatest priority $w$. Some original blue $K_k$ on a set $C$ selected $e$ as its minimum-priority generic crossing edge. The sets $C$ and $S$ intersect only at the endpoints of $e$. Otherwise a triple in the intersection would have all three edges originally blue and all three would have to be recolored, but they cannot all cross the cut.

Fix the internal bit assignment of $S$, an original pattern on $S$ whose $h\ge1$ blue edges cross the cut, one of those edges $e$, and a candidate $C$ sharing just its endpoints. Condition on the labels of $S$ and $C$ that realize the pattern and the blue clique, make $e$ generic, and give $C$ at most $C_0k$ nongeneric pairs. We use this last condition locally on $C$. We do not condition on $\mathcal G$.

Given the bits of $S$, the number $X_C$ of vertices of $C$ on the first side has law $1+\mathrm{Bin}(k-2,1/2)$, since the endpoints of $e$ are opposite. Let $d_C$ be the number of generic crossing pairs in $C$. Then
$$
d_C-1\ge k^2/4-(X_C-k/2)^2-C_0k-1.
$$
Given the cut on $C$, the priority requirement has probability density at most
$$
w^{h-1}(1-w)^{d_C-1}\,dw,qquad 0\le w\le q.
$$
The $h-1$ other original blue edges of $S$ must have priority at most $w$. The $d_C-1$ competing edges in $C$ must have priority at least $w$. These lists of edges are disjoint, so the priorities are independent conditional on the cut and the labels. The shared edge $e$ supplies the density $dw$.

Using $1-w\le e^{-w}$, the conditional bit law and the same Hoeffding integral as in the blue calculation give
$$
\mathbb E[(1-w)^{d_C-1}\mid\text{bits of }S,\text{labels}]
\le O_\gamma(1)\exp(-wk^2/4)
$$
uniformly over these locally good labels. In fact $wk\le\gamma<2$ controls the centered-square moment, and $w(C_0k+1)$ is bounded. Thus we may use this bound for locally good $C$ and drop the local goodness restriction when bounding its label probability.

Conditional on the labels of $S$, sum the original blue probability over the candidates $C$ for a generic pair $e$. By (3) this costs at most
$$
\binom{N-k}{k-2}\,8\,2^{-m+O((\log k)^2)}
\le (B/2)^k e^{o(k)}.
$$
Here $\binom{N-k}{k-2}\le\binom Nk (k)_2/(N)_2$ with $(u)_2=u(u-1)$, so the inequality follows from (2) and the definition of $T_k$.

Write $d_S\le k^2/4$ for the number of crossing pairs in the given cut of $S$. Sum over original patterns of $S$ and the choice of its greatest-priority blue edge. By (1), the pattern probabilities cost at most $2^{-m+O((\log k)^2)}$ each. For $d_S>0$ the remaining priority contribution at $w$ is at most
$$
O_\gamma(1)e^{-wk^2/4}
\sum_{h=1}^{d_S}\binom{d_S}{h}h w^{h-1}
=O_\gamma(1)e^{-wk^2/4}d_S(1+w)^{d_S-1}
\le O_\gamma(k^2).
$$
When $d_S=0$ the sum is zero. Integration up to $q$ gives $O_\gamma(k)$. The estimate is uniform in the bits of $S$. Finally sum over its $\binom Nk$ choices and use (2). The probability of a red $K_k$ together with $\mathcal G$ is at most
$$
(B^2/2)^k e^{o(k)}=o(1).
$$
Adding $\Pr(\mathcal G^c)=o(1)$ proves red avoidance. The minimum-priority rule is what supplies the factor $e^{-wk^2/4}$ opposing the sum over internal patterns. Both colors are therefore avoided with probability tending to one.

## Number of edits and a deletion variant

The procedure selects at most one edge per original blue clique. At fixed $1<B<\sqrt2$, its expected edit count is at most $B^k e^{o(k)}=o(N)$ by (1) and (2). Thus with high probability the repaired graph avoids both cliques on the original vertex set while changing $o(N)$ edges. In this range the unedited graph already has a blue $K_k$ with high probability.

For $N/T_k\to B<2^{3/4}$ another option is to allow a final vertex deletion. Use $\gamma=3/2$. On the event $\mathcal G$, the expected counts multiplied by its indicator are bounded above by $(B e^{-3/8})^k e^{o(k)}$ for surviving blue cliques and $(B^2/2)^k e^{o(k)}$ for final red cliques. These are first-moment bounds on the counts themselves from the two union-bound calculations. Both are $o(N)$ since $N=2^{k/2+o(k)}$. Markov's inequality and $\Pr(\mathcal G)\to1$ give $o(N)$ surviving cliques with high probability. Deleting one vertex per surviving clique leaves $(1-o(1))N$ vertices. This yields a family of Ramsey-avoiding colorings at every such order. On the unrestricted diagonal its resulting coefficient $2^{1/4}/e$ lies below Spencer's $\sqrt2/e$. [Spencer's lower bound as recalled in Bradač, equation (5)](https://arxiv.org/html/2605.28793v3#S1)

The [Lean certificate](PriorityRepair.lean) verifies the two-endpoint intersection and the greatest/minimum priority witness. An [independent finite replay](verify_priority_repair.py) checks the same implications on every five-vertex graph and cut.
