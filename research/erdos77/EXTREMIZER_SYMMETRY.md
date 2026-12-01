# Extension probabilities and the number of nonisomorphic extremizers

Let $N=M_k=R(k,k)-1$. Write $U_k$ for the number of color-preserving isomorphism classes of $k$-avoiders on exactly $N$ vertices. Fix any labeled $k$-avoider $H$ on $n=N-m>0$ vertices. Complete it by choosing the $d=mn+\binom m2$ other edge colors independently and fairly. If $P(H)$ is the probability of reaching extremal order this way, then
$$
P(H)\le 2^{-d}\,U_k (N)_m (2k-3)^n. \tag{1}
$$
Here $(N)_m=N(N-1)\cdots(N-m+1)$. The bound holds even when $H$ is chosen to maximize its extension probability.

## Bounding the automorphism group by the two clique caps

Suppose the red and blue clique numbers of a nonempty graph on $n$ vertices are at most $r,s$, respectively. Its color-preserving automorphism group has order at most $(r+s-1)^n$.

Choose one pivot and split the other vertices into its red and blue neighborhoods. Repeat inside each nonempty child set until every vertex has served as a pivot. At a node with $a$ vertices the pivot has an orbit of size at most $a$ under the automorphism group of that node's induced graph. Its stabilizer restricts injectively to the product of the automorphism groups of the two children, since their vertex sets partition the other vertices and the two colors distinguish the parts. Induction therefore bounds the order of the original group by $\prod_v a_v$, where $a_v$ is the number of vertices present when $v$ became a pivot.

On a path ending at a pivot $v$, every earlier pivot whose red child was taken forms a red clique together with all other such pivots and $v$. Hence there are at most $r-1$ such decisions, and similarly at most $s-1$ blue decisions. Each pivot has at most $r+s-1$ ancestors including itself. The sum $\sum_v a_v$ counts the same ancestor–descendant pairs by their first member, so it is at most $n(r+s-1)$. The arithmetic–geometric mean inequality gives $\prod_v a_v\le(r+s-1)^n$.

For a fixed representative of an extremal isomorphism class, any completion is a pullback under a labeling of its vertices. There are $(N)_m$ choices for the images of the new labels. For any such choice, the remaining graph either fails to be isomorphic to $H$ or admits exactly $|\mathrm{Aut}(H)|$ isomorphisms from $H$. In fact the number of labelings producing the same completion is the order of the full representative's automorphism group. The upper bound from counting all labelings suffices. Apply the preceding estimate with $r=s=k-1$, sum over the $U_k$ representatives, and divide by $2^d$ to obtain (1).

There is an exact count behind (1). For a representative $T$ let $b(T,H)$ be the number of ordered $m$-tuples of distinct vertices of $T$ whose removal leaves a graph isomorphic to $H$. Then $2^dP(H)=|\mathrm{Aut}(H)|\sum_{[T]}b(T,H)/|\mathrm{Aut}(T)|$. The sum runs over extremal isomorphism classes, and follows by counting the same labelings with their exact multiplicities.

## An unconditional tradeoff at the true Ramsey orders

Let $q_k(j)$ be the probability that a fair $j$-vertex coloring avoids monochromatic $K_k$. Averaging $P(H)$ over the uniformly chosen labeled $k$-avoiders at $n$ yields $q_k(N)/q_k(n)$. Thus with $m=2s$ and $J_k(s)=\ln(q_k(N-2s)/q_k(N))$,
$$
\ln U_k+J_k(s)\ \ge\
\left(2s(N-2s)+\binom{2s}{2}\right)\ln2
-2s\ln N-(N-2s)\ln(2k-3). \tag{2}
$$
If $\ln k=o(s)$ and $s=o(k)$, the right side is $(2\ln2-o(1))sN$, using the elementary exponential lower and upper bounds for $N$. In particular, if a single host has extension probability $\exp[-o(sN)]$, then there must be at least $\exp[(2\ln2-o(1))sN]$ nonisomorphic extremizers. If $\ln U_k=o(sN)$ and a host is extendable, the fraction of choices of its new edges that succeed is between $2^{-d}$ and $2^{-d+o(d)}$. The lower bound counts one valid completion. Already for $m=\lceil a\log_2 k\rceil$ with fixed $a>1$, the lower bound on $\ln U_k-\ln P(H)$ is at least $(a-1-o(1))N\ln k$.

In fact put $W_k(j)=\sum_{[H]}1/|\mathrm{Aut}(H)|$ over the $j$-vertex avoiding isomorphism classes. There are exactly $j!W_k(j)$ labeled avoiders. The identity $\ln W_k(N)+J_k(s)=d\ln2-\ln(N)_m+\ln W_k(n)$ proves (2) with the potentially smaller quantity $W_k(N)$ in place of $U_k$, using just one old host for the bound $W_k(n)\ge(2k-3)^{-n}$.

At a checkpoint with $J_k(s)=o(2^{-s}N)$, small loss gives $M_k\le(1+o(1))2^s M_{k-s}$. If also $\ln k=o(s)$, (2) forces exponentially many isomorphism classes on the scale $sN$. The number of classes is unknown in the asymptotic range. [Cross-scale comparison](EXTREMAL_COUNT_TRANSFER.md) · [Exact enumeration at the first nontrivial Ramsey orders](EXTREMAL_CATALOGUE_COUNTS.md)
