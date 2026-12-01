# Measuring the deletions needed for a Ramsey extension by a block

Fix a finite red–blue complete graph and positive integers $r,s$. We seek a partition into a class $A$ with no red $K_r$ and a class $B$ with no blue $K_s$. Let $d$ be the minimum number of vertices that must be deleted before such a partition exists. This is a deletion distance for the generalized split graphs studied by Gyárfás. [Gyárfás, *Generalized Split Graphs and Ramsey Numbers*](https://www.renyi.hu/~gyarfas/Cikkek/84_gensplitramsey.pdf)

In a linear order call a vertex a pivot when it is both the last vertex of a red $r$-clique and the first vertex of a blue $s$-clique. Then
$$
 d=\min_{\text{orders}}\#\{\text{pivots}\}.
$$
In fact a particular set $X$ permits the partition after deletion if and only if some order places all pivots inside $X$. For the forward implication order the classes as $A,X,B$. A vertex in $A$ cannot end a red $r$-clique, and one in $B$ cannot start a blue $s$-clique. Conversely, put all vertices outside $X$ which do not end a red $r$-clique in $A$ and put the remaining vertices outside $X$ in $B$. The last vertex of any red $r$-clique in $A$ would contradict membership in $A$. The first vertex of a blue $s$-clique in $B$ would be a pivot outside $X$. Lean checks this equivalence for every finite two-coloring and deletion set. [Formal proof](OrderedPivot.lean)

Suppose the host avoids monochromatic $K_k$, has order $n$, and $1\le r,s<k$. Put $M_k=R(k,k)-1$ and $J=R(k-r+1,k-s+1)-1$. For any valid split after $d$ deletions, replace the deleted set by a coloring on $J$ vertices with red cap $k-r$ and blue cap $k-s$. Join this block to $A$ in red and $B$ in blue. A red clique meeting the block has at most $k-r$ block vertices and at most $r-1$ exterior vertices. A blue clique satisfies the analogous cap. Thus
$$
 d\ge [J-(M_k-n)]_+.
$$
At true extremal order this forces at least $J$ pivots in **every** order. The case $r=s=k-1$ has $d=1$, since deleting any vertex permits using its original edge colors to partition the rest. The random-order argument below adapts the ordered-pair count of Ferber and Shapira, which follows Pluhár's greedy coloring method. [Ferber and Shapira, Section 2](https://www.math.tau.ac.il/~asafico/propb.pdf)

Write $u_v$ for the number of red $r$-cliques containing $v$, and $w_v$ for the blue $s$-clique count there. A red and a blue clique through $v$ have disjoint wings outside $v$. A uniformly random order puts the red wing before $v$ and the blue wing after it with probability $(r-1)!(s-1)!/(r+s-1)!$. A union bound at each vertex gives
$$
 \sum_v\min\left(1,\ u_vw_v\frac{(r-1)!(s-1)!}{(r+s-1)!}\right)
 \ge [J-(M_k-n)]_+ .                                                \tag{1}
$$
For a sharper bound give every vertex an independent uniform priority in $[0,1]$. Conditional on priority $x$ at $v$, the red-wing and blue-wing success events depend on disjoint sets of other vertex priorities and are independent. Absence events within the red family are positively associated, since they are decreasing events in the independent earlier-vertex indicators. The same holds for blue absence using later-vertex indicators. Thus the left side of (1) can be replaced by the smaller quantity
$$
 \sum_v\int_0^1
   [1-(1-x^{r-1})^{u_v}]
   [1-(1-(1-x)^{s-1})^{w_v}]\,dx .
$$
Use the empty-product convention. Only the order–deletion equivalence is currently formalized in Lean.

For example, with $r=s=k-1$ in a true extremizer, the number of red–blue pairs of top cliques which meet is at least $(2k-3)!/((k-2)!)^2$. With $r=s=k-j+1$, $2\le j\le k$, one instead has at least $M_j$ pivots in every order. In particular, at least $M_j/2$ vertices have $u_vw_v\ge M_j(2r-1)!/[2M_k((r-1)!)^2]$. Otherwise the truncated sum in (1) is less than $M_j$. A numerical bound on this distribution in large extremizers could give upper bounds on the smaller Ramsey numbers. Such control across all scales remains open.
