# Opposite-color clique overlaps in a Ramsey extremizer

Let $k\ge3$, $r=k-1$, $N=R(k,k)-1$, and let $h$ be the minimum number of monochromatic $K_k$’s in any coloring on $N+1$ vertices. In every $K_k$-avoiding coloring $G$ on $N$ vertices, the number of intersecting pairs consisting of a red and a blue $K_r$ is at least

$$
h\,\frac{(2r-1)!}{((r-1)!)^2}.
$$

Two extensions of the same coloring give another constraint. After deleting any one vertex from $G$, at most a quarter of the possible assignments of incident colors to its replacement preserve avoidance. Both statements hold at every index, independently of the ratio of consecutive Ramsey numbers.

## Counting opposite-color pairs by their shared vertex

Write $a_v,b_v$ for the numbers of red and blue $K_r$’s through $v$. A red and a blue clique share at most one vertex, so the desired pair count is $D=\sum_v a_v b_v$. Every red-blue marking of the vertices of $G$ contains at least $h$ cliques whose vertices and edges all have the same color. Indeed, make each mark the color of the edge to one new vertex. Every monochromatic $K_k$ in the extension contains the new vertex.

Order the vertices uniformly at random. Mark each vertex red unless that would complete an entirely red-marked red $K_r$, in which case mark it blue. There are no red violations at the end, hence there are at least $h$ entirely blue-marked blue $K_r$’s. For each such clique $B$, its earliest vertex $v$ was marked blue because a red clique $A$ through $v$ had every other member marked red earlier. Every member of $A\setminus\{v\}$ precedes $v$, and every member of $B\setminus\{v\}$ follows it. Distinct $B$’s give distinct ordered pairs $(A,B)$.

For any fixed intersecting pair the probability of this order condition is $((r-1)!)^2/(2r-1)!$, by counting orders on its union. Every permutation realizes the condition for at least $h$ pairs. Taking expectations proves the bound. The factorial factor alone is asymptotic to $4^r\sqrt r/(2\sqrt\pi)$. This argument uses Pluhár’s random greedy ordering, which Ferber and Shapira also used to count single-vertex intersections in hypergraphs without Property B. Here the two families have prescribed colors and every marking has at least $h$ violations. [Pluhár, *Greedy colorings of uniform hypergraphs*](https://www.inf.u-szeged.hu/~pluhar/greedy3.pdf) · [Ferber and Shapira, *A quantitative Lovász criterion for Property B*](https://arxiv.org/abs/1903.04968)

## Degree balance from vertex-dependent probabilities

Let $T$ be the total number of monochromatic $K_r$’s in $G$. Independently mark $v$ red with probability $p_v$. The probability that a red clique is marked entirely red is the product of its $p_v$’s, at most the mean of their $r$th powers by the arithmetic-geometric mean inequality. For blue use $1-p_v$. Every marking has at least $h$ violations, giving

$$
rh\ \le\ \sum_v\bigl(a_v p_v^r+b_v(1-p_v)^r\bigr).
$$

Minimizing separately at each vertex and then applying the arithmetic-geometric mean inequality to the two inverse powers shows

$$
rh\ \le\ \sum_v
\left(a_v^{-1/(r-1)}+b_v^{-1/(r-1)}\right)^{1-r}
\ \le\ 2^{1-r}\sum_v\sqrt{a_vb_v}.
$$

The minimum is zero if either count is zero. Cauchy–Schwarz now gives $D\ge r^2 4^{r-1} h^2/N$, an additional lower bound for the same overlap count. Since $\sum_v(a_v+b_v)=rT$, the inequality also gives

$$
\sum_v\bigl(\sqrt{a_v}-\sqrt{b_v}\bigr)^2
   \le r\bigl(T-2^r h\bigr).
$$

Thus near equality in the fair-marking bound $T\ge2^r h$ forces the *actual counting measures* of red and blue clique incidences to be close in squared Hellinger distance. The formula displays the unnormalized square-root discrepancy, without a factor of $1/2$. [Fair marking at the Ramsey threshold](SAMPLING_STABILITY.md)

## Two admissible replacements

Let $H=G-v$, and identify a proposed replacement with its set $X$ of red neighbors in $H$. Let $\mathcal A$ consist of the proposals that individually preserve avoidance. For any $X,Y\in\mathcal A$, including $X=Y$, add both proposed vertices and join them by a red edge. The coloring has $N+1$ vertices. Every monochromatic $K_k$ uses both new vertices, since either individual extension avoids $K_k$. Hence $X\cap Y$ contains at least $h$ distinct red $K_{k-2}$’s. Making the joining edge blue proves that $V(H)\setminus(X\cup Y)$ contains at least $h$ distinct blue $K_{k-2}$’s.

For example, draw $X,Y$ independently from any probability law on $\mathcal A$. For disjoint cliques $C,D$ of order $k-2$ in red and blue respectively, put $p_{C,D}=\Pr(C\subseteq X,\ D\cap X=\varnothing)$. In each pair of draws there are at least $h^2$ choices of a red and a blue clique in the two agreement sets, which are disjoint. Independence gives the exact moment inequality $\sum_{C,D}p_{C,D}^2\ge h^2$. When $k=3$, every singleton qualifies in either color.

Finally, the increasing closure of $\mathcal A$ is intersecting, since every two original red neighborhoods intersect. Its fair measure is at most $1/2$ by pairing every subset with its complement. The decreasing closure has the same bound, since every two original blue neighborhoods intersect. Harris’s inequality for an increasing and a decreasing event under independent fair bits bounds the measure of their intersection by the product of their measures. This intersection contains $\mathcal A$, so **at most $1/4$ of all proposals belong to $\mathcal A$**. The proof applies to every $K_k$-avoiding $H$ on $R(k,k)-2$ vertices, including those with no admissible replacement. It uses agreements between two extensions of the same host. The bounds leave the convergence of $R(k,k)^{1/k}$ open. [Harris’s correlation inequality](https://doi.org/10.1017/S0305004100034241) · [A separate bound from star disagreements](STAR_DIAMETER.md)
