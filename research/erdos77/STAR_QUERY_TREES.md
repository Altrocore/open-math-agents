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
