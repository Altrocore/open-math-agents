# Search trees for adding one vertex to a Ramsey coloring

Let $G$ be a fixed red–blue complete graph on $n$ labeled vertices. A new vertex has one unknown edge color to each vertex of $G$. A decision tree queries one of those colors at a time. At each leaf it must name $r$ old vertices forming a monochromatic clique whose new edges all match its color. We assume such a witness exists for every assignment. This holds when $r=k-1$ and $G$ is any avoiding coloring of maximum order $R(k,k)-1$. The cost considered here is the number of leaves in a deterministic, always correct tree.

**Theorem.** For every $1<c<4$ there is $\eta_c>0$ such that, for all sufficiently large $r$, every such host with $n\le c^r$ needs at least $(4+\eta_c)^r$ leaves. In particular, **every maximum diagonal Ramsey coloring needs at least $4.01^{k-1}$ leaves** for all sufficiently large $k$, using the $3.8^{k+o(k)}$ bound of Gupta, Ndiaye, Norin and Wei. A decision tree may use the entire old coloring to choose each query. The assertion concerns trees querying the new edges individually. It gives no lower bound for a solver reusing derived clauses across branches. [Diagonal Ramsey upper bound](https://arxiv.org/abs/2407.19026)

## Counting continuations

Repeated queries can be contracted. At a node let $R,B$ be the old vertices whose new edges have been answered red and blue. Let $u$ be the largest red clique in $R$ and $v$ the largest blue clique in $B$, writing $u,v$ for their sizes and taking the empty-set maximum as zero. Put $a=r-u$, $b=r-v$, stopping the tree as soon as a witness has been found. Below any node the tree has at least $\binom{a+b}{a}$ leaves. At the boundary $ab=0$ this is one. At an interior node a red answer increases $u$ by at most one and leaves $v$ unchanged. A blue answer has the corresponding property for $v$. Backward induction on the tree and Pascal's identity give the bound. At the root this argument alone gives $\binom{2r}{r}$.

Define
$$
d=(|R|-u)+(|B|-v).
$$
It increases by exactly one whenever the next answer fails to enlarge its color's largest clique, and otherwise stays constant. If a prospective query vertex $x$ could enlarge the largest clique on **both** answers, its row of old edge colors disagrees with the answers already given in at most $d$ positions. Indeed, $x$ sees a red maximum clique of $R$ entirely in red and a blue maximum clique of $B$ entirely in blue. Every disagreement lies outside those two cliques. Lean verifies this finite counting step. [Lean lemma](StarQuery.lean)

## A typical query history

Write $H_2$ for binary entropy in bits. Choose real parameters $\log_2 c<\alpha<\beta<2$ and a sufficiently small $\sigma>0$ satisfying
$$
0<\sigma<\min\{\alpha/2,(\beta-\alpha)/2\},
\qquad \alpha[1-H_2(\sigma/\alpha)]>\log_2 c.                 \tag{1}
$$
Take $L_0=\lfloor\alpha r\rfloor$ and $L_1=\lfloor\beta r\rfloor$. Follow the tree with independent fair answers. For probability calculations extend any early terminal transcript with fresh queries up to $L_1$. There are enough vertices, since $n\le 2r-2$ would allow an assignment with fewer than $r$ answers in each color.

For each fixed old vertex $x$, while $x$ has yet to be queried, the next answer to any other query disagrees with the corresponding entry of its row with probability $1/2$, conditional on all the past. At and after the first query to $x$, use independent dummy fair bits for this count. The resulting sequence is iid fair for each fixed $x$. Thus the probability that some vertex still unqueried at $L_0$ disagrees with fewer than $\sigma r$ answers is bounded by
$$
n\,2^{-L_0}\sum_{j<\sigma r}\binom{L_0}{j}=o(1)
$$
by (1). Independence between different rows is unnecessary. Once this event has been excluded, every later query vertex already has at least $\sigma r$ disagreements on the first $L_0$ positions.

Consequently, while $d<\sigma r$, at least one of the two possible answers increases $d$. The probability that $d$ still falls short of $\lfloor\sigma r\rfloor$ at $L_1$ on these histories is $o(1)$. To see this, designate one incrementing answer from the past at each step until the target is hit. Thereafter designate any answer. The indicators of receiving the designated answer are independent fair bits conditional on the history at $L_0$. Their sum in $L_1-L_0$ steps exceeds the target with probability $1-o(1)$ by (1). This argument also works on the padded process.

With probability $1-o(1)$ the two answer counts at $L_1$ are each $\beta r/2+O(r^{2/3})$. On these histories neither color has reached $r$ answers, so every traversed node is in the original tree. Thus $(1-o(1))2^{L_1}$ distinct, actual nodes have these counts and $d\ge\lfloor\sigma r\rfloor$.

## The exponent

Let $h=1-\beta/2>0$. At each of those nodes, the two deficits $a,b$ equal $hr+o(r)$ *before adding* the red and blue contributions to $d$. Truncate the contributions to nonnegative integers of total $\lfloor\sigma r\rfloor$. For fixed total $a+b$, the binomial coefficient is smallest at one of the two endpoints of this allocation, by symmetry and unimodality. Stirling's formula then gives at least $2^{(2h+\sigma)H_2(h/(2h+\sigma))r-o(r)}$ leaves below each node. Summation yields
$$
\liminf_{r\to\infty}\frac{\log_2(\#\text{leaves})}{r}
\ \ge\ \beta+(2h+\sigma)H_2\!\left(\frac{h}{2h+\sigma}\right).       \tag{2}
$$
The right side exceeds $2$ because $(2h+\sigma)H_2(h/(2h+\sigma))$ equals $2h$ at $\sigma=0$ and has positive derivative $\log_2[(2h+\sigma)/(h+\sigma)]$. This proves the theorem uniformly over hosts and search trees.

| Host order bound | $\alpha$ | $\beta$ | $\sigma$ | Certified eventual lower bound on leaves |
|---:|---:|---:|---:|---:|
| $3.81^r$ | 1.978 | 1.988 | 0.0047 | $4.01^r$ |
| $3.49^r$ | 1.932 | 1.964 | 0.015 | $4.03^r$ |
| $1.45^r$ | 1.30 | 1.67 | 0.183 | $4.39^r$ |
| $1.42^r$ | 1.28 | 1.67 | 0.189 | $4.40^r$ |

All strict inequalities for these rows reduce to comparisons of integer powers. The first row applies to true extremizers by the published diagonal upper bound, since $r=k-1$. The second row also applies using the stronger upper bound from the project's certified profile calculation, conditional on its analytic inputs. [Exact parameter checks](verify_star_query_bounds.py) · [Stronger upper-bound inputs](cd3/README.md)

At the first two nontrivial exact orders, the pentagon has a six-leaf optimal tree for $r=2$. The Paley graph on 17 vertices has a **22-leaf** optimal tree for $r=3$, exceeding the basic Pascal bound of 20. The finite replay minimizes the sum of the child costs over every fresh query. Square multipliers preserve the Paley coloring, while a nonsquare multiplier fixing the first query exchanges its two branches. Child binomial lower bounds let the exact minimization visit just 24 nonterminal states after symmetry reduction. [Paley replay](verify_star_tree_paley.py)

The tree certifies that a single fixed host cannot accept another vertex. A comparison between maximum orders at different forbidden clique sizes is still missing. Gyárfás identifies the corresponding vertex partition obstruction in maximum Ramsey colorings. The separate resolution results of Lauria, Pudlák, Rödl and Thapen concern certifying that the *old graph itself* has no large clique or independent set, with a different formula. [Gyárfás on split-critical graphs](https://doi.org/10.1006/jcta.1997.2833) · [Related proof-complexity result](https://arxiv.org/abs/1303.3166)

## What short trees would imply about Ramsey numbers

Let $n_k=R(k,k)-1$ and let $T_k$ be the smallest possible number of leaves, allowing the choice of any maximum-order avoiding host. Along any subsequence with $R(k,k)^{1/k}\to\sqrt2$, every sufficiently large index satisfies $T_k>n_k^{4.27}$. Indeed $n_k^{1/(k-1)}\to\sqrt2$ too. The last row gives $T_k\ge4.40^{k-1}$, and $\log(4.40)/\log(\sqrt2)>4.27$.

Conversely, suppose on some infinite subsequence there exist trees with $T_k\le n_k^{4+o(1)}$. Then on that subsequence
$$
\liminf R(k,k)^{1/k}\ \ge\ 4.39^{1/4}>1.447.
$$
To see this, take any convergent subsequence of the roots with limit below $1.45$. For large indices $n_k\le1.45^{k-1}$, so the third row and the proposed upper bound imply $4.39^{k-1}\le n_k^{4+o(1)}$. Limits at or above $1.45$ already satisfy the conclusion. A quartic tree construction for one true extremizer at each large index would therefore improve the classical exponential lower base. The two finite examples do not supply that construction.

## Fixed query orders

Suppose the old coloring avoids $K_{r+1}$ in both colors. For any fixed $2<\lambda<4$, put $L=\lfloor\lambda r\rfloor$. A tree that queries vertices in a fixed order until it has a witness needs at least $(1-o(1))2^L$ leaves. The same bound holds if the sets of the first $L$ queried vertices belong to a family of $2^{o(r)}$ fixed $L$-sets, allowing unused queries to pad early terminal paths. We require $n\ge L$, which holds for true extremizers for large $r$ since a uniformly colored $K_L$ has expected monochromatic $K_{r+1}$ count $2\binom{L}{r+1}2^{-\binom{r+1}{2}}=o(1)$.

Fix one such set $Q$ and draw a uniform random star. In the blue-edge graph induced by $Q$, a red witness is an independent set of size $r$ contained among the red answers. The independence number of the blue-edge graph is at most $r$, so we can assume it equals $r$. Write $\epsilon=r/L-1/4$, which tends to $1/\lambda-1/4\in(0,1/4)$. The expected independence number after taking the red answers is at most $r-\epsilon^2 L/3$ by Alon's Theorem 1.7. Changing one star bit changes that independence number by at most one. Bounded differences gives probability at most $\exp(-2\epsilon^4 L/9)$ of a red witness. Exchanging colors gives the same bound for a blue witness. [Alon, *Hitting all maximum independent sets*](https://arxiv.org/pdf/2103.05998)

A union bound over the $2^{o(r)}$ sets shows that with probability $1-o(1)$ none contains a witness. These histories reach actual depth-$L$ nodes. Each such node has probability $2^{-L}$, and any two have disjoint leaf sets. In particular, fixed-order trees satisfy $\liminf_{r\to\infty}r^{-1}\log_2 T\ge 4$, where $T$ denotes the number of leaves.

There is an elementary proof for $\lambda=5/2$. Each color on $Q$ has at most $(L/r)^r$ cliques of size $r$. Starting with unit vertex weights, sum the products of weights over the $r$-cliques. For each nonadjacent pair of positive weight, move the combined weight to the vertex with the larger coefficient. The sum cannot decrease because no product contains both. The final support is a clique of size at most $r$, so the sum is at most $(L/r)^r$ by arithmetic–geometric mean. Conditional on $s$ red answers in $Q$, a union bound over red $r$-cliques then gives witness probability at most $(L/r)^r\binom{s}{r}/\binom{L}{r}$. At $s=L/2+O(1)$ the exponent divided by $r$ tends to
$$
\log_2(5/2)+(5/4)H_2(4/5)-(5/2)H_2(2/5)
=\tfrac14\log_2(729/1280)<0.
$$
The exponent stays negative for $|s-L/2|\le\delta r$ for a sufficiently small fixed $\delta>0$, and the binomial tail outside this interval is exponentially small.

## Two successive mismatch thresholds

For unrestricted query trees with $n\le 1.45^r$, applying the mismatch argument at two depths raises the eventual leaf lower bound to $4.46^r$. Multiply each table entry by $r$ and round down.

| Row check depth $\alpha$ | Stop depth | Target mismatch count $\sigma$ |
|---:|---:|---:|
| $1.18$ | $1.47$ | $0.14$ |
| $1.47$ | $1.67$ | $0.23$ |

For each row, $\alpha[1-H_2(\sigma/\alpha)]>\log_2(1.45)$. Thus with probability $1-o(1)$ all vertices still unqueried at the row check depth have at least $\lfloor\sigma r\rfloor$ disagreements with the history. As in the one-stage argument, until $d$ reaches that target, at least one answer to each query increases $d$. In the first interval the number of fair designated answers has mean $(0.145+o(1))r$, so $d$ reaches $\lfloor0.14r\rfloor$ with probability $1-o(1)$. In the second interval there are $(0.10+o(1))r$ designated answers in expectation, and only $(0.09+o(1))r$ further increments are needed. Binomial concentration therefore gives $d\ge\lfloor0.23r\rfloor$ at depth $\lfloor1.67r\rfloor$ with probability $1-o(1)$. The balanced answer count and padding argument from the one-stage bound still apply.

The calculation in (2) now gives a limiting lower bound of $1.67+0.56H_2(0.165/0.56)> \log_2(4.46)$ for the base-two logarithm of the number of leaves divided by $r$. Both row checks and the last comparison are strict integer-power inequalities after clearing denominators. Since $4.46>1.45^{4.02}$, the bound exceeds $n^{4.02}$ in this range. Thus if $T_k\le n_k^{4+o(1)}$ on an infinite subsequence, then $\liminf R(k,k)^{1/k}\ge 1.45$ on that subsequence. A quartic construction for true extremizers remains open here.
