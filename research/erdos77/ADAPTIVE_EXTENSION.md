# A linear-depth tree of star queries

Write $M_k=R(k,k)-1$. Let a red-blue coloring with no monochromatic $K_t$, where $t=\lfloor 1.1k\rfloor$, contain a set $S$ of $M_k-q$ vertices with no monochromatic $K_k$. Write $X$ for the vertices outside $S$. A query at $z\in S$ asks for the color of the edge from $z$ to an unknown $x\in X$.

**Theorem.** Fix $c>0$. If $0\le q\le \exp(k/10000)$ and $|X|\ge cM_k$, then for all sufficiently large $k$ there is a complete binary tree of queries of depth $\lfloor k/30000\rfloor$. Every sequence of answers along a root-to-leaf path is realized by an outside vertex. At each node, each answer retains at least $1/300000$ of the outside vertices that reached the node. Thus the family of stars from $X$ on $S$ has linear Littlestone dimension. The next query may depend on earlier answers. The theorem assumes the presence of the indicated induced set $S$.

## A clique matching every template

A template assigns either red or blue to each seed vertex. Put $u=\lfloor k/2000\rfloor$ and $r=k-u$. Every template contains an $r$-clique whose edges and vertex assignments all have the same color. Indeed, suppose the red-assigned part has no red $K_r$ and the blue-assigned part has no blue $K_r$. Take a separate $(u+1)$-avoiding coloring on $M_{u+1}$ vertices and join its vertices to each seed vertex in the assigned color. A mixed monochromatic clique has at most $u+r-1=k-1$ vertices. This would give a $k$-avoiding coloring on $M_k-q+M_{u+1}$ vertices.

For large $k$, $M_{u+1}>q$. To see the numerical margin, a fair coloring on $\lfloor 2^{(m-1)/2}\rfloor$ vertices has an expected number of monochromatic $K_m$’s at most $2/m!$. Consequently $\log M_m\ge (m-1)\log(2)/2-O(1)$, and $\log(2)/4000>1/10000$. The proposed coloring would exceed $M_k$, which proves the template assertion.

## Counting outside vertices near the template on its clique

Let $T\subseteq S$ be a matched clique of order $r$ and let $e=\lfloor k/100000\rfloor$. The number of outside vertices that disagree with the template on at most $e$ positions of $T$ is at most
$$
B_k=\binom re\bigl(R(t-r+e,t)-1\bigr).
$$
Indeed, cover the positions of disagreement with an $e$-subset $D$ of $T$. All vertices covered by that choice send the clique's color to every vertex of $T\setminus D$. A clique of their own in that color of order $t-r+e$ would extend to a $K_t$, and a $K_t$ in the other color is also forbidden. Summing over $D$ gives the bound.

Using natural logarithms, put $H(a,b)=(a+b)\log(a+b)-a\log a-b\log b$. The binomial Ramsey bound gives
$$
\limsup_{k\to\infty}\frac{\log B_k}{k}
\le H(0.10051,1.1)+10^{-5}(1+\log 100000)<0.3457.
$$
Here $t-r+e\le0.10051k$, and $\binom re\le (\exp(1)r/e)^e$. For the last inequality, $H(0.1,1.1)=0.1\log12+1.1\log(12/11)<0.34423$, and $\partial_a H(a,1.1)\le\log12<2.485$ for $a\ge0.1$. The term from the choice of $D$ is less than $0.000126$.

## Building the tree

At any node let $W\subseteq X$ be the outside vertices consistent with all the answers so far. Use their coordinatewise majority colors as a template, resolving ties arbitrarily, and take a matched clique $T$ in $S$. If $|W|>2B_k$, more than half the vertices of $W$ disagree on more than $e$ positions of $T$. Some $z\in T$ therefore has more than $e|W|/(2r)$ disagreements. These are the minority answers at $z$, so both children retain at least $e/(2r)\ge1/300000$ of $W$ for large $k$. An earlier query on the same path is constant on $W$ and cannot be the splitting coordinate.

Starting with $|X|\ge cM_k$, every node down to the specified depth has at least $cM_k(300000)^{-k/30000}$ vertices. Its logarithm divided by $k$ has lower limit at least $\log(2)/2-\log(300000)/30000>0.3461$, strictly above the bound for $B_k$. Thus every required split is available and all leaves have witnesses.
