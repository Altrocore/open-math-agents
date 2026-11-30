# A linear-size certificate for the lower Ramsey endpoint

Put $M_k=R(k,k)-1$. In a coloring with no monochromatic $K_{k+1}$, call a seed an inclusion-maximal induced set with no monochromatic $K_k$. Consider seeds that contain **disjoint** red and blue cliques of size $k-1$. Every largest $(k+1)$-avoider has such a seed for all sufficiently large $k$.

For any such seed of size $m$ in a host of order $N$,
$$
                N\le m+2k^2\,2^{m-2k+2}.                                      \tag{1}
$$
Consequently a sufficient condition for $R(k,k)^{1/k}\to\sqrt2$ is that at every sufficiently large index **some** largest upper coloring admit one such seed on at most $(5/2+o(1))k$ vertices. Conversely every such seed in every largest upper coloring already needs at least $2k+\log_2 M_{k+1}-O(\log k)\ge(5/2-o(1))k$ vertices. The existence of a seed meeting the proposed upper bound is open. The same sufficient condition allows an upper host of order $M_{k+1}e^{-o(k)}$.

## Finding the two cliques

Take a vertex-saturated $(k+1)$-avoider on $N>k^2$ vertices, $k\ge3$. Every assignment of red and blue labels to its vertices has a monochromatic $k$-clique whose vertices all have the same label as its edge color, by testing a new vertex with these incident colors. Greedily pack $k$ disjoint red $k$-cliques: the union of fewer than $k$ red cliques has no blue $K_k$, so label the union blue and its complement red. A vertex outside the final union belongs to a blue $K_k$ by cloning it with a blue twin edge. This blue clique misses at least one of the packed red cliques, since it touches at most $k-1$ of them. [Related saturation packing](https://arxiv.org/abs/2004.06097)

Let $A,B$ be the disjoint red and blue $k$-cliques so obtained. Each $b\in B$ has a blue neighbor in $A$, and each $a\in A$ has a red neighbor in $B$. For each $a$ list the vertices of $B$ for which $a$ is their only blue neighbor in $A$, and for each $b$ list the vertices of $A$ for which $b$ is their only red neighbor in $B$. We can delete one $a$ and one $b$ so that both remaining requirements hold. If each side has an empty list, delete a vertex with an empty list on each side. If all lists on the $A$ side are nonempty, they partition all of $B$ into singletons. The blue cross edges form a perfect matching, and all the $B$ lists are empty since $k-1\ge2$. Delete a matched pair. The other case exchanges colors. The remaining two $(k-1)$-cliques have $k$-avoiding union: a mixed red $K_k$ would need the whole remaining red clique and one blue-side vertex fully red to it; the blue case is analogous. Extend their union to any inclusion-maximal $k$-avoiding seed.

## Encoding the exterior witnesses

Write $A',B'$ for the two prescribed $(k-1)$-cliques in the seed and $E=S\setminus(A'\cup B')$, of size $m-2k+2$. Every exterior vertex is joined in one color to a seed clique of size $k-1$ in that color, by maximality. Each given red witness is joined entirely in red to at most $k$ exterior vertices: two such vertices cannot share a red edge, so they form a blue clique. The same holds in blue.

A red witness $C$ is determined by its subset of $E$ and its optional single vertex in $B'$. Once these are chosen, $C\cap A'$ contains **every** vertex of $A'$ red-adjacent to all the chosen vertices. An omitted compatible vertex would enlarge $C$ to a forbidden red $K_k$ in the seed. Thus there are at most $k2^{|E|}$ red witnesses, and the same bound holds for blue. Multiplying by the maximum load $k$ and adding the seed proves (1).

For the lower bound on $m$ in a largest upper host it suffices to consider $m<5k$, since $M_{k+1}<4^{k+1}$. In that range $N-m=(1-o(1))N$ by the classical lower bound, and taking base-two logarithms of (1) proves the claim. For the conditional upper bound, insert the proposed seed size into (1) and use the classical lower root bound at every index. [Erdős's lower bound](https://doi.org/10.1090/S0002-9904-1947-08785-1)

## A further necessary off-diagonal bound

If $3k-4-m>0$, such a host also satisfies
$$
          R(m-2k+5,k+1)>\frac{N-m}{2k}.                                       \tag{2}
$$
Assign each exterior vertex to one of its matching witnesses. Group the red ones by their optional vertex $b$ in $B'$, with a separate group for absence; group the blue ones symmetrically. Some group contains at least $(N-m)/(2k)$ vertices. Suppose its color is red and let $U=S\setminus B'$. With $b$ absent its witnesses are maximum red cliques of size $k-1$ in $U$. With $b$ present, after removing $b$ they are maximum red cliques of size $k-2$ in the red neighbors of $b$ in $U$. Both maximal-size assertions follow from seed avoidance.

For a family of maximum cliques of size $r$ on $n$ vertices, the intersection has at least $2r-n$ vertices by Hajnal's lemma. To see the intersection-union inequality, add one maximum clique $C$ to an existing family with intersection $I$ and union $V$. The sets $I\setminus C$ and $C\cap V$ together form a clique, since each vertex of $C\cap V$ belongs to some old clique containing $I$. Thus $|I\setminus C|\le|C\setminus V|$. Induction gives $|I|+|V|\ge2r$. [Hajnal's clique inequality](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p1/pdf/)

Since $|U|=m-k+1$, both types of nonempty red group have a common red clique of size at least $3k-4-m$, counting $b$ when present. Every member of the group sees it entirely in red. The group therefore avoids a red $K_{m-2k+5}$ and a blue $K_{k+1}$, giving (2). A seed achieving $(5/2+o(1))k$ in an upper host of near-maximum exponential order would in particular require a coloring of essentially the same logarithmic order with red cap at most $(1/2+o(1))k$ and blue cap $k$.

On the catalogue 42-vertex $(5,5)$-avoider the red triangle $(4,8,11)$ and blue triangle $(17,27,28)$ extend to a maximal $4$-avoiding seed by adding $34,26,41$. Exhausting all 667 choices of zero, one or two extra vertices shows that nine is the minimum size for these prescribed triangles. This finite example makes no assumption about the exact value of $R(5,5)$. [Reproducible enumeration](verify_record_gluing.py)
