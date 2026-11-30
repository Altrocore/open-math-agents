# A lower bound for Ramsey growth from rooted clique counts

Write $M_k=R(k,k)-1$. Let $G$ be any red-blue coloring on $n$ vertices avoiding a monochromatic $K_k$, let $t=k+s$ with $1\le s\le k-2$, and set $h=\lceil t/2\rceil$. Write $C^c_h(v)$ for the number of $h$-cliques of color $c$ containing $v$, and $D=M_t-n$.

## Attaching twins

Select a set $W$ of marked vertices. For $v\in W$ call color $c$ safe if every $c$-colored $h$-clique through $v$ contains fewer than $s$ other marked vertices. At every marked vertex with a safe color, add one twin, using any safe color on the edge between the two copies. Between distinct original vertices and their copies use the original color.

The result has no monochromatic $K_t$. Otherwise project one such clique down to its $q$ distinct original vertices. They form a clique of the same color $c$, with $h\le q\le k-1$. Exactly $i=t-q\ge s+1$ roots are used twice. All are marked and received a $c$-colored twin edge. Since $h\ge s+1$, there is an $h$-subset of the projection containing one of these roots and at least $s$ others used twice. This contradicts the color being safe at that root. A kernel proof on Lean 4.33.1 checks the actual twin graph, avoidance and its vertex count. [Lean source](TwinGrowth.lean)

Mark each vertex independently with probability $p>0$. Conditional on $v$ being marked, let $P_c(v)$ be the probability its color $c$ is unsafe. This event depends only on marks among its $c$-neighbors. The red and blue neighbor sets are disjoint, so the two events are independent even after conditioning on $v$. Counting the twins in expectation gives a finite lower bound on the actual Ramsey order:
$$
 M_t-n\ \ge\ p\sum_{v\in G}(1-P_R(v)P_B(v)),\qquad
 P_c(v)\le\min\left(1,\binom{h-1}{s}p^s C_h^c(v)\right).
$$
For the second bound, sum over $h$-cliques through $v$ and $s$-subsets of the other vertices. A vertex qualifies as soon as one color is safe. The color with fewer cliques can differ from vertex to vertex.

In particular let $L>0$ and let $m_L$ count vertices at which at least one color has at most $L$ rooted $h$-cliques. With $B=\binom{h-1}{s}$, take $p=\min(1,(2BL)^{-1/s})$. Each of these vertices contributes at least $p/2$, whence
$$
           M_t\ge n+\tfrac12 m_L\min(1,(2BL)^{-1/s}).
$$
This holds for every input, including the largest $k$-avoiding colorings. It requires only a count of ordinary cliques in the original graph.

## An exact criterion for adaptive choices of twin colors

For each color $c$ and $s+1\le i\le\lfloor t/2\rfloor$, list the $i$-sets contained in some $c$-clique of size $t-i$ in $G$. For a marking to be feasible, its $c$-marked vertices must contain none of those sets. Conversely these conditions suffice. A forbidden clique projects to such a clique of size $t-i$ and doubles exactly $i$ of its vertices. In the other direction, take one copy at every vertex of the listed supporting clique and take both copies at the indicated $i$ roots. This characterization allows both the marked subset and its colors to depend on the input graph. It is the criterion used for the small exact maxima below.

One consequence holds for every subset $Y$ of the base graph and every red-blue assignment to its vertices. Consider the $(s+1)$-sets in $Y$ with all their vertices assigned color $c$ which extend to a $c$-clique of order $h$ in $G$. Every vertex set meeting all such sets, counting both colors, has size at least $|Y|-D$. Otherwise more than $D$ vertices remain and all can be doubled in their assigned colors. Any forbidden projection would contain $s+1$ doubled roots extending to an $h$-clique, contradicting the deletion. In particular a maximal disjoint family contains at least $(|Y|-D)/(s+1)$ such sets. Their completions may lie outside $Y$ and may overlap.

## What an exponentially small increase would require

Take a true $k$-extremizer, so $n=M_k$. If $D/n\le A\exp(-\delta k)$ for fixed $A,\delta>0$, choose $p=\exp(-\delta k+\sqrt k)$ for large $k$. Apart from at most $2D/p\le 2An\exp(-\sqrt k)$ vertices, both $P_R(v)$ and $P_B(v)$ exceed $1/2$. Indeed a vertex with either probability at most $1/2$ contributes at least $p/2$ to the lower bound. At every remaining vertex and in **each** color,
$$
          C_h^c(v) > \frac{\exp\big(s(\delta k-\sqrt k)\big)}{2\binom{h-1}{s}}.
$$

There is a packing conclusion at each such vertex. Use as edges all $s$-subsets of its $c$-neighbors that, together with $v$, lie in a $c$-clique of size $h$. The probability that the marked neighbors contain an edge equals $P_c(v)$. If a set $Z$ meets every edge, that probability is at most $p|Z|$. The union of a maximal family of disjoint edges meets every edge, so the family has size greater than $1/(2ps)$. The $s$-sets are disjoint. Their extensions to $h$-cliques need only exist individually.

For $t=\lfloor 1.1k\rfloor$, one low-rank cut of the kind described in the [extension theorem](EXTENSION_GROWTH.md#what-low-rank-would-imply-for-the-limit) implies $D/n\le2\exp(-k/2000)$ for all sufficiently large $k$. Consequently, in **every** true $k$-extremizer, all but a fraction at most $4\exp(-\sqrt k)$ of its vertices lie in at least
$$
                     \exp\big((1/20000-o(1))k^2\big)
$$
distinct red $K_h$'s and at least as many blue $K_h$'s. The bound follows from $s=\lfloor k/10\rfloor$ and $\binom{h-1}{s}\le 2^k$. Each color at the same vertices has a family of at least $\exp((1/2000-o(1))k)$ disjoint $s$-sets extending with the root to such cliques. These requirements follow from a single cut in the larger extremizer and quantify over all smaller extremizers, with no nesting requirement. Establishing or excluding infinitely many such cuts remains open.

## Sharp endpoint and finite checks

At $t=2k-2$ the largest number of twins that can be added to any true $k$-extremizer, when every original is retained, is exactly $M_k-1$. For the upper bound, a choice of twin color at every root is a template. Inserting a new vertex with these incident colors must create a monochromatic $K_k$, so a $(k-1)$-clique matches the template at every one of its vertices. Doubling all its roots gives $K_{2k-2}$. For the lower bound, leave one root $z$ undoubled and give every other root the color of its edge to $z$. A forbidden clique would need exactly $k-1$ doubled roots, all in the same color. Together with $z$ they already form a monochromatic $K_k$ in the input.

For $k=4$, the seventeen-vertex Paley coloring permits exactly six added twins at $t=5$. Every edge lies in a triangle of its own color, so two red-marked roots cannot form a red edge and two blue-marked roots cannot form a blue edge. Each group has at most three vertices, and disjoint opposite-color triangles realize six. At $t=6$ the endpoint gives sixteen added twins. These are maxima for this specified extension rule.

The corresponding random-coloring calculation gives an exact exponent for the best choice of twins even after observing the seed. It simultaneously constructs a much larger unrestricted extension on the same seed. [Random benchmark](RANDOM_TWIN_GAIN.md) · [Finite checks](verify_twin_growth.py)
