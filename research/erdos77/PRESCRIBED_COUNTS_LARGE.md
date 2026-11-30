# Prescribing up to $k^{Dk}$ monochromatic cliques

For every fixed $D>0$ and all sufficiently large $k$, there is a single order $n_k$ such that **every integer $0\le h\le k^{Dk}$** occurs as the exact number of monochromatic $K_k$’s in a red-blue coloring of $K_{n_k}$. All counted cliques are red, every clique has order at most $k$ in either color, and
$$
n_k<R(k,k),\qquad \left(\frac{n_k}{R(k,k)}\right)^{1/k}\longrightarrow 1.
$$
The order can depend on $D$ and $k$. Determining the minimum count at the exact order $R(k,k)$ remains open in general. The construction below enlarges the range in the [elementary prescribed-count construction](PRESCRIBED_COUNTS.md).

## Graphs with a prescribed number of largest cliques

Write $t_a(F)$ for the number of $a$-cliques in a graph $F$. Suppose $\omega(F)\le a$, $\alpha(F)\le s$ and $a,s\ge1$. For every integer $0\le d\le t_a(F)$ there is a graph $J$ with
$$
t_a(J)=d,\qquad \omega(J)\le a,\qquad \alpha(J)\le as,\qquad |J|\le a(|F|+1).
$$
For $d=0$ take the empty graph. For $a=1$ take $d$ isolated vertices. Otherwise order the vertices of $F$ and count $a$-cliques in successive prefixes. If a prefix attains $d$, use it. If the count jumps over $d$, let $P$ be the preceding prefix and $v$ the next vertex. The increment is $t_{a-1}(F[P\cap N(v)])$. By induction realize $d-t_a(P)$ as the number of $(a-1)$-cliques in a graph $J'$ of clique number at most $a-1$. Add a universal vertex to $J'$ and take the disjoint union with $F[P]$. Every $a$-clique in the new component uses the universal vertex. The independence numbers of the components add to at most $s+(a-1)s$, and the order is at most $|P|+1+(a-1)(|F|+1)$.

Fix an integer $r\ge2$ with $(r+1)/2>D$. Bradač’s off-diagonal lower bound gives a $K_{r+1}$-free graph $F$ with $\alpha(F)\le s$ and $m=s^{r-o(1)}$ vertices as $s\to\infty$. We may take $m\le s^r$ by restriction. [Bradač, *Off-diagonal Ramsey numbers*, version 3](https://arxiv.org/abs/2605.28793v3)

For a vertex set $X$ of size $u\ge6s$, at least $u/2$ vertices have degree at least $u/(3s)$ in $F[X]$. Otherwise the low-degree vertices number more than $u/2$, and greedy selection gives an independent set of size greater than $(u/2)/(1+u/(3s))\ge s$. To build an ordered $r$-clique, start with all $m$ candidates, choose a high-degree vertex and keep its neighbors among the candidates. After $i$ choices at least $m/(3s)^i$ candidates remain. At each depth $0\le i\le r-2$ this exceeds $6s$ for large $s$. At depth $r-1$ any candidate completes the clique. Dividing by $r!$ gives
$$
Q:=t_r(F)\ \ge\ \frac{m^r}{2^{r-1}r!(3s)^{r(r-1)/2}}
\ \ge\ s^{r(r+1)/2-o(1)}.
$$
Thus every integer weight from $1$ to $Q$ is realized by the $r$-cliques of a graph with red clique cap $r$, blue clique cap $rs$, and at most $r(m+1)$ vertices, interpreting edges as red.

## Encoding a count and fixing the order

Set $s=\lfloor k/\log k\rfloor$ and $\ell=\lfloor k/r\rfloor$. For large $k$, $Q\ge2$ and $Q^\ell\ge k^{((r+1)/2-o(1))k}\ge k^{Dk}$. For $h\ge1$, write $h-1$ in base $Q$ with exactly $\ell$ digits, allowing leading zeroes. Compare a second digit string to it from left to right. The two states are *equal so far* and *already less*. At a digit $d_i$ the transitions equal-to-equal, equal-to-less and less-to-less have respective weights $1,d_i,Q$, the numbers of possible next digits. Start in the equal state, omit zero-weight transitions and accept either final state. The total number of digit strings accepted is $h$.

Use one layer per digit. In the first layer omit transitions starting in the less state. Represent each transition by a graph realizing its weight as an $r$-clique count. Color edges between distinct transition graphs in the same layer blue. Between successive layers color a cross edge red exactly when the preceding transition ends in the state where the next one starts. Color all edges between nonconsecutive layers red. A red clique has at most $r$ vertices per layer. A red clique of size $r\ell$ takes an $r$-clique from one transition graph in every layer, so its choices are counted by the accepted paths with their transition weights. There are exactly $h$ such cliques. A blue clique meets at most two consecutive layers and at most three transition graphs per layer, hence has size at most $b=6rs$. Add $k-r\ell$ mutually red vertices red to the entire layered graph. Every red $K_k$ now contains all these vertices. This core has polynomial order $v$ in $k$, uniformly over $h$, and $v\ge k$. For $h=0$, use a core on $k$ vertices with every edge red except one blue edge, so its blue cap is two and its red cap is $k-1$.

Let $R_*=R(k,k-b)$, where the first argument is the red target. Take an avoiding coloring on $R_*-1$ vertices and retain $R_*-1-(v-k)$ of them. Join these vertices to the entire core in blue. Red $K_k$’s lie in the core, and any blue clique has at most $(k-b-1)+b=k-1$ vertices. The resulting order $n_k=R_*-1+k$ is the same for every $h$.

To check the size available for the restriction, iterate the Pascal Ramsey inequality from $(k,k)$ until one coordinate has decreased by $b$. Each terminal Ramsey number is at most $R_*$. The number of terminal paths is $2\sum_{i=0}^{b-1}\binom{b-1+i}{i}=\binom{2b}{b}$, so $R_*\ge4^{-b}R(k,k)$. Here $b=o(k)$, and $R(k,k)\ge 2^{k/2-O(1)}$ by the fair-coloring first moment. Thus $R_*-1$ exceeds the polynomial cost for large $k$. The coloring for $h=0$ gives $n_k<R(k,k)$. These bounds give the claimed root ratio.

A stronger quantitative choice is possible. Fix any $0<\epsilon<1$, set $s=\lfloor k^\epsilon\rfloor$, and choose the fixed integer $r$ so that $\epsilon(r+1)/2>D$. The same calculation gives $Q^\ell\ge k^{(\epsilon(r+1)/2-o(1))k}$ and $b=O_{D,\epsilon}(k^\epsilon)$. Consequently all the prescribed counts occur at one order with $0<\log(R(k,k)/n_k)\le O_{D,\epsilon}(k^\epsilon)$. This bound holds for each fixed $D,\epsilon$ and all sufficiently large $k$.

The finite replay constructs all nine triangle counts from zero to eight using a complete tripartite graph with two vertices in each part. It also checks all ten counts of red four-cliques from zero to nine in a two-layer weighted construction. It enumerates the cliques from the resulting edges. [Finite verifier](verify_prescribed_counts.py)
