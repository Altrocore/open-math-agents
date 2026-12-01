# Clique counts and vertex deletion at adjacent Ramsey thresholds

Write $M_k=R(k,k)-1$. There is an absolute $c>0$ such that for every $k\ge8$ there are two colorings of the same order $n\ge cM_k$ with the following properties.

- Both avoid every monochromatic $K_k$ and contain the same prescribed $(k-3)$-extremizer as an induced subgraph.
- The numbers of red cliques of every size agree, as do the numbers of blue cliques of every size. All the corresponding equal-class, fair-completion occupancy probabilities agree.
- To destroy every monochromatic $K_{k-1}$, the first coloring requires exactly $\lfloor(k-4)/2\rfloor$ vertex deletions. The second requires one.

The discrepancy also affects random sampling. At one common retention probability the probabilities of retaining a monochromatic $K_{k-1}$ differ by a factor asymptotic to $(1-e^{-1})\sqrt{\lfloor(k-4)/2\rfloor}$. These are colorings at a fixed positive fraction of the extremal order. The argument gives no comparison between two colorings of order exactly $M_k$.

## Two colorings with the same clique counts

Fix $m\ge2$. Make three internally red sets $X,Y,Z$ of sizes $2m,m,m$. All $Y$–$Z$ edges are blue. Write $Y=\{y_1,\ldots,y_m\}$. The set $X$ contains ordinary vertices $x_1,\ldots,x_m$, one vertex $u$, and $m-1$ further vertices. The blue neighbors of $x_i$ in $Y$ consist of $y_i$ alone. The vertex $u$ is blue to all of $Y$ and the further vertices are red to all of $Y$.

In coloring $A_m$, each vertex of $Z$ is blue precisely to the ordinary vertices of $X$. In coloring $B_m$, each vertex of $Z$ is blue precisely to $u$ and the $m-1$ further vertices of $X$. This specifies every edge.

For a color $a$ put $C_a(H;x)=\sum_{i\ge0}c_{a,i}(H)x^i$, counting the empty clique once. The two colorings agree on $X\cup Y$. The red cliques that meet $Z$ contribute $((1+x)^m-1)(1+x)^m$ in both colorings. They use a nonempty subset of $Z$ and any subset of its $m$ common red neighbors in $X$. A blue clique meeting $Z$ has at most one vertex from each of the three sets. In both colorings there are $m$ such singletons, $2m^2$ such edges, and $m^2$ such triangles. This proves equality of both polynomials.

The maximum red clique size is $2m$. A red clique meeting $Z$ has at most $2m$ vertices. If it uses a nonempty set of $s$ vertices of $Y$, its potential red neighbors in $X$ are the $m-s$ ordinary vertices with unmatched indices and the $m-1$ further vertices. The set $X$ itself realizes $2m$. The maximum blue clique size is three. The blue triangles in $A_m$ are exactly $\{x_i,y_i,z\}$ for $1\le i\le m$ and $z\in Z$. They include $m$ disjoint triangles and are all hit by $Y$. The blue triangles in $B_m$ are exactly $\{u,y,z\}$ for $y\in Y,z\in Z$, and all contain $u$.

## Joining either coloring to a true extremizer

Set $j=k-3$, $m=\lfloor(j-1)/2\rfloor$ and take any coloring $F$ on $M_j$ vertices avoiding both colors of $K_j$. The minimum number of vertices hitting all its blue $(j-1)$-cliques is at least $j-1$. Indeed, start with a coloring on $R(j,j-1)-1$ vertices avoiding a red $K_j$ and a blue $K_{j-1}$. Join it by blue edges to a red clique of size $j-1$. This gives

$$
M_j\ge R(j,j-1)-1+(j-1).
$$

Once all blue $(j-1)$-cliques in $F$ have been hit, at most $R(j,j-1)-1$ vertices remain. In particular $F$ contains a blue $(j-1)$-clique.

Let $G_A$ and $G_B$ be the blue joins of $F$ with $A_m$ and $B_m$ respectively. For a blue join the blue clique polynomial is the product of the component polynomials, and the red polynomial is their sum minus one. Each graph has red clique number at most $j-1$ and blue clique number $(j-1)+3=k-1$. Every monochromatic $K_{k-1}$ is precisely the union of a blue $(j-1)$-clique in $F$ and a blue triangle in its other component. To hit all such unions one must hit all cliques on at least one side. The two exact deletion numbers are therefore $\min\{m,\tau_F\}=m$ and $\min\{1,\tau_F\}=1$, where $\tau_F\ge j-1$.

Both graphs have $n=M_j+4m$ vertices. Conlon, Fox and Sudakov proved $R(l+1,l+1)\le C R(l,l)$ with an absolute $C$. Iterating three times gives $M_k<C^3(M_j+1)\le2C^3 M_j$, so the claimed fraction is uniform in $k$. [Conlon, Fox and Sudakov, *Short proofs of some extremal results III*, remark after Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

There is also an explicit fraction along infinitely many indices. For any $\epsilon>0$, infinitely many $j$ satisfy $M_{j+3}\le(64+\epsilon)M_j$. Otherwise iterating the opposite inequality in steps of three would contradict $M_l<4^l$, the elementary binomial Ramsey bound. Thus $\limsup_k n/M_k\ge1/64$ for this family. The use of top blue triangles allows incidence information to vary: if the top blue cliques of a gadget had size two, the minimum number of vertices meeting them would equal its order minus its red clique number, already given by the red polynomial.

## What uniform sampling distinguishes

For the equal-class graphon with between-class colors given by an $n$-vertex $H$ and independent fair edges within classes, the monochromatic probability on $t\ge2$ independent points is

$$
\frac1{n^t}\sum_{a\in\{\mathrm{red},\mathrm{blue}\}}\sum_{b=1}^t
c_{a,b}(H)\!
\sum_{\substack{m_1+\cdots+m_b=t\\m_i\ge1}}
\frac{t!}{\prod_i m_i!}\,2^{-\sum_i\binom{m_i}{2}}.
$$

Indeed the occupied classes must form a clique in the chosen color, and the inner sum assigns positive occupancies in a fixed ordering of these classes. This gives identical probabilities in the two constructions for every $t$. A uniform $w$-vertex restriction of either graph also has the same expected number of cliques of each color and size $b\le w$, given by $c_{a,b}(H)\binom wb/\binom nb$.

Retain vertices independently with probability $p$. In $A_m$ a blue triangle survives exactly when some vertex of $Z$ and both ends of at least one matched pair $\{x_i,y_i\}$ survive. In $B_m$ survival requires $u$ and at least one vertex each of $Y$ and $Z$. Thus the probabilities are respectively

$$
[1-(1-p)^m][1-(1-p^2)^m],
\qquad
p[1-(1-p)^m]^2.
$$

For either full host multiply by the same positive probability that $F$ retains a blue $(j-1)$-clique. At $p=m^{-1/2}$ the first displayed probability tends to $1-e^{-1}$ and the second is asymptotic to $m^{-1/2}$. This proves the claimed ratio, even if the common probability coming from $F$ is small. Intersection data among the cliques enter the probability that any one survives.

## A separation in the order retained

The preceding adjacent-level example separates the numbers of deleted vertices. A different pair separates the orders of the surviving subsets themselves. Let the red graph $A$ be the six-vertex tree with arms of lengths $1,2,2$. Let the red graph $B$ be $C_5$ and one isolated vertex. Their red clique polynomials are $1+6x+5x^2$ and their blue clique polynomials are $1+6x+10x^2+5x^3$. For $A$, the only independent triple containing its center consists of the center and the two leaves of the longer arms. Without the center one must choose the leaf of the short arm and one endpoint of each of the two remaining edges. For $B$ each independent triple consists of the isolated vertex and a nonadjacent pair of cycle vertices.

Take the $d$-fold lexicographic powers $A^{\circ d}$ and $B^{\circ d}$, where two words receive the color of their first distinct coordinates. For a lexicographic product $H\circ J$ the color-$a$ polynomial is $C_a(H;C_a(J;x)-1)$, by choosing the nonempty occupied fibers. Thus the two powers have the same full polynomials and both have red maximum $2^d$ and blue maximum $3^d$.

At forbidden size $2^d+1$ their largest avoiding subsets have orders exactly $4^d$ and $5^d$. The two bipartition classes of $A$ are blue triples. Their products partition $A^{\circ d}$ into $2^d$ blue cliques, which bounds the retained size by $4^d$. The endpoints of the two longer arms after removing the center and its short leaf induce two red disjoint edges on four vertices. Their $d$-fold power attains the bound. In $B$ the five cycle vertices alone have both color maxima two, giving $5^d$ retained vertices. To see the reverse bound, give weight $1/2$ to each of the five blue triples in $B$. Every vertex is covered with total weight at least one. Their Cartesian products in the power are blue cliques, and the product weights cover each word with total weight at least one. The sum of the weights is $(5/2)^d$, bounding the size of a subset with blue maximum $2^d$ by $5^d$.

For an exponential-order version take the same $F$ on $N=M_j$ vertices as above and put $H_A=F\circ A^{\circ d}$, $H_B=F\circ B^{\circ d}$. They still have equal clique polynomials, now on $6^dN$ vertices with forbidden size $3^d(j-1)+1$. Set the lower forbidden size to $t=2^d(j-1)+1$. In $H_B$ keep the cycle power in every fiber. This retains $5^dN$ vertices and every monochromatic clique has at most $2^d(j-1)$ vertices.

Put $b=\lfloor j/16\rfloor$. Greedily extract disjoint blue $b$-cliques of $F$ until fewer than $R(j,b)$ vertices remain, using that red $K_j$ is absent. The binomial Ramsey bound gives $R(j,b)\le\binom{j+b-2}{b-1}\le(17e)^{j/16+O(1)}=o(N)$, since the classical random-coloring bound gives $N\ge2^{j/2-o(j)}$. Above each extracted clique, the $2^d$ blue classes of the inner power partition its fibers into $2^d$ blue cliques. A $t$-avoiding subset of $H_A$ can keep at most $2^d(t-1)$ vertices there. For fixed $d$ the total retained order is at most

$$
(N/b)\,2^d(t-1)+6^d o(N)=(16+o(1))\,4^d N .
$$

One can therefore make the ratio of the two maximum retained orders arbitrarily large by first choosing a fixed $d$, then taking $j$ large. Here $\log(6^d M_j)=\Theta_d(3^d j)$, so the host orders are exponential in their own forbidden sizes. The fixed-fraction comparison with the true Ramsey order applies to the adjacent-level construction proved above. Neither construction decides the limit of $R(k,k)^{1/k}$.
