# Maximum cliques in a Ramsey extremizer after recoloring two blocks

Write $M_k=R(k,k)-1$, $n=M_k$, and $r=k-1$. Call a coloring **valid** if it has no monochromatic $K_k$. An edge is **pivotal toward red** if it is blue and changing it to red would produce a red $K_k$. Its endpoints then have a common red $K_{r-1}$ in their red neighborhoods. Call this clique a witness for the edge. Define pivotality toward blue by exchanging the colors.

**Theorem.** Let $A,B$ be disjoint prescribed sets, each containing at least $an$ vertices for a fixed $a>0$. From any valid coloring on $n=M_k$ vertices, one can recolor edges inside $A$ and inside $B$ to obtain another valid coloring with $\Omega_a(n^2)$ edges pivotal toward each color. The resulting coloring has at least
$$
                 \Omega_a\!\left(\frac{n^2\ln k}{k^2}\right)
$$
distinct $K_{k-1}$'s of **each** color. Every edge outside the two interiors keeps its original color. Thus the conclusion holds for at least one extremizer extending each feasible prescription of those fixed edges. It makes no assumption about the number of isomorphism classes of extremizers.

## Forcing pivotal edges of both colors

As long as a move preserves validity, change a blue edge of $A$ to red or a red edge of $B$ to blue. Each move increases the number of edges bearing the prescribed color in the two interiors, so the process terminates. Every remaining blue edge of $A$ is then pivotal toward red. Every remaining red edge of $B$ is pivotal toward blue. A witness may use vertices outside the block of its endpoints.

We use the Erdős–Szemerédi density theorem in the following form. If a valid graph has $m\ge e^{ck}$ vertices for fixed $c>0$, both colors occupy at least a fixed fraction $\delta(c)>0$ of its pairs, for all large $k$. This applies to each prescribed block since the classical Ramsey lower bound gives $\ln M_k\ge ((\ln2)/2-o(1))k$. We obtain $\Omega_a(n^2)$ pivotal edges of each type. The recoloring and density argument works at any valid order satisfying the same exponential lower bound. [Erdős and Szemerédi, *On a Ramsey type theorem*](https://combinatorica.hu/~p_erdos/1972-08.pdf) · [Spencer, *Ramsey's theorem—A new lower bound*](https://doi.org/10.1016/0097-3165(75)90071-0)

## Counting single-vertex exchanges

Consider **any** valid graph for $k\ge3$, one fixed color, its family of $T$ cliques of order $r$, and the number $P$ of edges pivotal toward that color. Let $X$ be the graph on the $T$ cliques that joins two when their intersection has size $r-1$. Choosing one witness for each pivotal edge $xy$ assigns it a distinct edge of $X$. The two cliques are the witness extended by $x$ or by $y$, and their symmetric difference recovers $\{x,y\}$. We claim
$$
 P\le |E(X)|\le
 \min\left\{\frac{r(r-1)}2T,\
              \frac{r-1}{\ln r}\ln(T!)\right\}.                     \tag{1}
$$
This includes $T=0,1$ with $0!=1$.

Take any nonempty induced subgraph of $X$ on $t$ cliques. At a clique $C$, group its neighbors by the removed vertex $x\in C$. Let $D_x$ consist of $x$ and all vertices $y$ for which $C-x+y$ belongs to this group, and put $d_x=|D_x|$. The sets $D_x$ are pairwise disjoint. A replacement belonging to two groups would see every vertex of $C$ in the chosen color and make a $K_k$. Within a group all vertices see the $(r-1)$-clique $C-x$ in the chosen color. An edge of that color between any two would again make a $K_k$. Therefore $D_x$ is an opposite-color clique and $d_x\le r$. In particular,
$$
                  \deg(C)=\sum_{x\in C}(d_x-1)\le r(r-1).
$$

Give the original vertices independent uniform real weights in $[0,1]$ and give each clique the sum of its vertex weights. A clique $C$ has larger weight than all its neighbors precisely when each $x\in C$ has the largest weight in its own $D_x$, apart from a null tie event. Disjointness gives this event probability $\prod_{x\in C}d_x^{-1}$. Every realization with distinct clique weights has at least one local maximum, so some $C$ has probability at least $1/t$. For this $C$,
$$
 \sum_x\ln d_x\le\ln t,\qquad
 \deg(C)\le\frac{r-1}{\ln r}\sum_x\ln d_x
          \le\frac{r-1}{\ln r}\ln t.
$$
The middle bound is the chord inequality for $\ln$ on $[1,r]$. Remove this clique and repeat on the remaining induced graph. Every exchange edge is counted once, and summing $\ln t$ from $t=1$ to $T$ gives (1).

Apply (1) to the recolored extremizer in each color. If $T>n^2$ the claimed count follows directly. Otherwise $\ln(T!)\le T\ln T\le2T\ln n$. The binomial Ramsey upper bound gives $\ln n=O(k)$. Combining this with $P=\Omega_a(n^2)$ proves the theorem.

The elementary maximum-degree estimate alone yields $\Omega_a(n^2/k^2)$. The second term of (1) accounts for the logarithmic improvement. A previous edge-boundary argument gives the elementary count in a uniform labeled extremizer under a small-enumeration hypothesis. Inequality (1) strengthens the count for any individual host with many pivotal edges. The recoloring argument produces the host with no enumeration hypothesis. Ordinary generalized saturation studies the number of subgraphs when every missing edge completes a fixed forbidden graph. Here the opposite clique cap bounds each replacement group, and the two prescribed blocks enforce the two directions simultaneously. [Earlier edge-boundary estimate](EDGE_NOISE.md#clique-witnesses-and-sparse-enumeration-at-exact-orders) · [Kritschgau, Methuku, Tait and Timmons, *Few $T$ copies in $H$-saturated graphs*](https://arxiv.org/abs/1810.00939)

## An overlap correction for consecutive Ramsey orders

Let $T_*$ count the order-$r$ cliques of both colors in any valid $n$-vertex graph. In each color choose a matching in its exchange graph and let $J$ be the total number of matched pairs. No order-$r$ clique is used twice. Distinct pairs may share original vertices. For every $p\in[0,1]$,
$$
                 M_{k-1}\ge pn-p^r T_*+p^{r+1}J .                      \tag{2}
$$
Retain each vertex independently with probability $p$. For every matched pair whose entire union survives, mark a single vertex in the intersection for deletion. The intersection has $r-1\ge1$ vertices. For each other surviving order-$r$ clique mark any one vertex for deletion. This destroys every such clique and uses at most the number of surviving cliques minus the number of wholly surviving pairs. A matched pair has $r+1$ vertices in its union. Taking expectations proves (2), regardless of overlaps among different unions.

An exchange graph with $P$ pivotal edges represented in it and maximum degree at most $\Delta=r(r-1)$ has a matching of size at least $P/(2\Delta-1)$. Each edge in a maximal matching covers itself and at most $2\Delta-2$ other edges, together covering the whole graph. The constructed extremizer therefore permits $J=\Omega_a(n^2/k^2)$ in (2) with $n=M_k$. The negative term still involves the total number $T_*$ of maximum cliques. The lower bound on this count supplies no upper bound to insert into (2), so this comparison does not establish a numerical gain in $M_{k-1}/M_k$, convergence of the Ramsey root, or an improvement over $\sqrt2$.

## Where the witnesses survive sampling

There is also a choice of extremizer for which **every** subset of fixed positive relative size contains many pivotal endpoint pairs of each type. Fix $0<\alpha<1$ and divide the labels as evenly as possible into $g^2$ cells arranged in $g$ rows and $g$ columns. Prescribe red inside each row and blue inside each column between distinct rows. Optimize agreement by valid single-edge moves as above. The integer $g$ will be a sufficiently large constant depending on $\alpha$.

Fix $W$ with $u=|W|\ge\alpha n$. Applying the density theorem to the row intersections of size at least $\sqrt n$ gives at least $\delta u^2/(4g)$ blue edges within rows for all large $n$, where $\delta>0$ is independent of $g,W$. Indeed the small rows lose at most $g\sqrt n=o(u)$ vertices, and Cauchy–Schwarz gives a sum of squared remaining row sizes at least $(u-o(u))^2/g$. The same calculation gives at least $\delta u^2/(4g)$ red edges within columns. At most $u\lceil n/g^2\rceil/2$ of the latter have both endpoints in the same cell. Taking $g\ge 16/(\delta\alpha)$ leaves at least $\delta u^2/(8g)$ of the prescribed blue pairs actually red. Thus $W$ contains $\Omega_\alpha(u^2)$ pivotal endpoint pairs toward each color. Pivotality here refers to the full host.

For an independent vertex sample with fixed retention $p>0$, take $\alpha=p/2$ in this construction. Designate one witness for each pivotal edge before sampling. Conditional on its endpoints surviving, its witness retains exactly $\operatorname{Bin}(k-2,p)$ vertices in law. For fixed $0<\epsilon<p$, a binomial tail bound and Markov's inequality show that only $o(n^2)$ endpoint pairs survive with fewer than $(p-\epsilon)(k-2)$ of their witness vertices, with probability tending to one. Since the sample has at least $pn/2$ vertices with high probability, both types still occur at a positive fraction of its pairs, with a surviving clique of this smaller order in their common neighborhood. This yields near-monochromatic witnesses inside the sample at the reduced order. Validity of the sample at that smaller Ramsey threshold would require a separate argument.
