# An obstruction for order-sensitive grid rules

Reading the two coordinate orders can change the clique size in a Boolean grid product. We isolate the only order-sensitive rule pair that can escape a quadratic lower bound on the full grid. In the constant-row and constant-column cases, the obstruction also handles deleted cells and independently permuted fibers.

Take two linearly ordered red–blue colorings $G,H$, each on $n\ge e^{ak}$ vertices and each avoiding monochromatic $K_k$. Let $S$ be a subset of the grid with density $\rho>0$ and write $L=\log(1/\rho)$. For mixed edges, whose two coordinates both differ, apply $F_+$ if the coordinate orders agree and $F_-$ if they disagree. The inputs to either Boolean rule are the colors of the two coordinate edges in $G,H$. A fiber may use an arbitrary permutation of its input vertices and either keep or swap the two colors. Such a permutation changes the fiber edges only. The mixed edge rule still uses the original coordinates.

**Theorem.** If either mixed rule has a constant row or column in its truth table and $L=o(k)$, then every such grid has a monochromatic clique of size $\Omega_a(k^2/(1+L))$. For the full grid with fixed unary rules inside each type of fiber and no fiber-specific permutations, the only pair that can escape a quadratic obstruction is XOR on one order relation and its complement on the other. Fixed unary rules may be the identity, the color swap, or a constant.

## Constant rows or columns

Suppose one rule has $F(c,*)=d$ for colors $c,d$. Fix a sufficiently small $\delta>0$ depending on $a$, and put $q=\lfloor\delta k\rfloor$. The Erdős–Szekeres bound gives $R(q,k)\le n^{1/8}$ for large $k$. Indeed its logarithm is bounded by
$$
k[(1+\delta)\log(1+\delta)-\delta\log\delta]+o(k),
$$
and the bracket tends to zero as $\delta$ tends to zero. Consequently any subset of at least $n^{1/8}$ vertices in an input graph contains a $q$-clique in either specified color. The same holds for any fiber after its individual permutation and color choice.

Choose
$$
r=\min\!\left(q,\left\lfloor\frac{\log n}{8(1+L)}\right\rfloor\right).
$$
There is a set of at least $n^{1/2}$ rows such that every $r$ of them have at least $n^{1/4}$ common retained columns. To see this, sample $2r$ columns uniformly with replacement. The expected number of their common rows is at least $n\rho^{2r}\ge n^{3/4}$ by convexity. The expected number of $r$-sets of these rows with fewer than $n^{1/4}$ common retained columns is at most $\binom nr(n^{-3/4})^{2r}\le n^{-r/2}$. Delete one row per such bad set in a sample maximizing the difference. [Fox and Sudakov, *Dependent Random Choice*](https://arxiv.org/abs/0909.3271)

Choose a $c$-colored $r$-clique from these rows. Split their common retained columns, in increasing order, into $r$ disjoint consecutive blocks, each of size at least $\lfloor n^{1/4}/r\rfloor\ge n^{1/8}$ for large $k$. Assign the blocks to the selected rows in increasing or decreasing order so that every mixed edge across two blocks uses the chosen constant-row rule. In each row select a $d$-colored $q$-clique from its assigned block, using that row's actual fiber coloring. All $rq$ cells form a $d$-clique. Inside a row this is by selection. Across rows their second coordinates differ, their first edge color is $c$, and their order relation selects the rule with output $d$. If there is a constant column, interchange the axes. Agreement and disagreement of orders are symmetric under this exchange.

Since $r=\Omega_a(k/(1+L))$ when $L=o(k)$, this proves the first claim. It permits arbitrary deletion of cells at the stated density and arbitrary per-fiber permutations and swaps. If an assigned block lies in a constantly colored fiber, it already supplies a monochromatic clique of size at least $n^{1/8}$. Thus constant coloring of individual fibers is also allowed.

## The exceptional pair on the full grid

If a fixed unary rule is constant, one whole fiber is monochromatic. Otherwise normalize the unary rules by relabeling the colors in $G,H$ and precomposing each mixed Boolean rule by the corresponding inverse swaps. This makes the fiber rules identities. Input swaps preserve whether a rule has a constant row or column. Thus any such row or column gives the quadratic obstruction just proved with $L=0$.

The only binary Boolean functions with no constant row or column are XOR and its complement. If the two mixed rules are equal, their common function fixes at least one diagonal color, meaning $F(c,c)=c$ for some $c$. The full grid on any $c$-colored $q$-clique from each input is a monochromatic $K_{q^2}$. If the two rules differ, their off-axis comparison is a comparison of directions in the two input tournaments. The next section shows that this rule pair can attain logarithmic clique caps.

## Logarithmic cliques for the exceptional pair

Take independent uniform tournaments on the ordered row and column sets, each of size $n$. Use a forward arc for red and a backward arc for blue to define each factor coloring. Within a common row or column the product inherits that factor coloring. For mixed edges the two possible exceptional rules compare the directions of the row arc and the column arc as seen from the two cells. In one rule, agreement gives red, and in the other, disagreement gives red. For either rule and either fixed clique color, all mixed edges in a clique therefore require the same relation, agreement or disagreement.

A set of cells has an incidence graph whose edges are the cells and whose vertices are its occupied rows and columns. If the cells form a monochromatic clique, this graph is a forest. A four-cycle is impossible because reversing the two columns in a comparison reverses the column arc without changing the row arc. For a cycle of length $2\ell$ with $\ell\ge3$, consider a cycle column $b$. Each row on the cycle joining two consecutive columns distinct from $b$ must see $b$ in the same direction from both columns. This follows by comparing those two cells to a cycle cell in column $b$. Deleting $b$ from the cyclic list of columns leaves a path, so all other cycle columns see $b$ in the same direction. Every cycle column would thus be a source or a sink in the tournament on the cycle columns, impossible on at least three vertices.

Fix a candidate with $t$ cells, $r$ rows, $s$ columns and $c$ incidence components. In a forest $t=r+s-c$. Each pair of rows in one component has a forced arc direction if the candidate is monochromatic. When the rows share a column, their common-column edge forces that direction by the axis coloring. For a longer incidence path between the rows, compare the first two cells sharing a column on the path separately to its final cell. The two mixed comparisons force the same direction from the first two rows to the final row. Apply induction along the shortened path. The same argument determines every pair of columns in a component.

There is at most one free bit for the arcs between any two components. Fix a cell in the second component and compare it to each cell in the first. The row and column arc directions in a comparison determine one another. As the cells move along adjacent edges of the first incidence component, they share a coordinate, so the directions propagate from one initial choice. Then move the fixed cell along adjacent edges in the second component. It too retains one coordinate at each step, which propagates the already determined directions to the next cell. All row and column pairs between the two components are covered in this way.

Thus for either target color, the probability a fixed forest candidate works is at most
$$
2^{-\binom{r}{2}-\binom{s}{2}+\binom{c}{2}}
\le 2^{-(r+s)t/4+t/2}.
$$
The inequality uses $2(r^2+s^2-c^2)-(r+s)t=(r-s)^2+c(r+s-2c)\ge0$. For fixed $r,s\le t$ there are at most $n^{r+s}(rs)^t$ candidates. With $m=\log_2 n$ and $t=\lceil 4m+12\log_2 m\rceil$, the union bound over the two colors and all $r,s$ is at most
$$
2t^2\,2^{\,t(m-t/4)+t/2+2t\log_2 t}=o(1).
$$
Here $m-t/4<0$ and $r+s\ge t$. Each input factor also has clique cap at most $2\log_2 n+O(\log\log n)$ with high probability by the ordinary first moment. These samples therefore witness that the exceptional pair can avoid quadratic growth. The order $n^2$ and cap bound $4\log_2 n+O(\log\log n)$ recover the classical random-coloring exponent. A transfer for true extremizers would require further information on the input factors. [Finite verification](verify_order_sensitive_grid.py)
