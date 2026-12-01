# Extracting nested subgraphs from an exponentially large coloring of known density

Suppose a sequence of red–blue colorings $G$ on $n$ vertices avoids monochromatic $K_k$, with $\liminf(\log n)/k\ge a>0$. Let the edge density of the rarer color tend to $p>0$. Fix $0<\lambda<1$ such that $R(\lfloor\lambda k\rfloor,k)/n$ is exponentially small. There is one nested chain of induced subgraphs for each host. For every fixed $0<\theta<\lambda p$, its subgraph after $t=\lfloor\theta k\rfloor$ steps avoids monochromatic $K_{k-t}$ and its order $m(t)$ satisfies
$$
 \liminf m(t)^{1/(k-t)}
 \ge\exp\!\left(\frac{a-\lambda B_{\theta/\lambda}(p)}{1-\theta}\right),
 \qquad
 B_s(p)=2h(s)-p h(s/p)-(1-p)h(s/(1-p)),
$$
where $h$ is binary entropy with natural logarithms. The construction uses only the given host. It works for hosts below the largest possible order. There is a separate argument at exact extremal order that works for every edge density. [Comparison at true Ramsey orders](WEIGHTED_SPINE_TRANSFER.md)

For example, take $a=1.2472$ and suppose the red edge density lies between $.4999-o(1)$ and $.5001+o(1)$. The off-diagonal source of Lu and Wang has $f(.9)<1.24546$, so $\lambda=.9$ works. In the formula one may use $p=.4999$ since for each $x$ the product $(p-x)(1-p-x)$ increases with $p\le1/2$. A subsequence argument handles nonconvergent densities. The table gives strict lower bounds for the roots of the orders **within the given host**.

| Fraction $\theta$ | .30 | .35 | .40 | .43 | .44 |
|---|---:|---:|---:|---:|---:|
| Lower limit of $m(t)^{1/(k-t)}$ | 2.6204 | 2.2292 | 1.7177 | 1.3356 | 1.1867 |

The input size and edge-density conditions are explicit. The earlier nested estimate using the same conditions reached $.265k$. At the last two entries the independent classical lower bound for the unrestricted Ramsey numbers is already stronger. [Earlier estimate](MATCHED_CLIQUE_TRANSFER.md) · [Pinned source and numerical replay](verify_weighted_spines.py)

## Finding a common distribution for the two colors

Name the rarer color red. Let $H$ be its symmetric adjacency matrix with zero diagonal and let $d(v)=n^{-1}\sum_u H_{vu}$, $P=n^{-1}\sum_vd(v)\le1/2$. Fix $0<\epsilon<1/4$. There is a probability distribution $w$ on the vertices, with every atom at most $8/(\epsilon n)$, such that at least $c\epsilon^3 n$ vertices have weighted red degree
$$
 d_w(v)=\sum_u w(u)H_{vu}\ \in\ [P-\epsilon,1-P+\epsilon]
$$
for an absolute $c>0$.

First test uniform weights against the narrower interval $[P-\epsilon/2,1-P+\epsilon/2]$. If at least $\epsilon n/8$ vertices qualify, we are done. Otherwise the vertices below and above the interval form classes $A,B$ each of size at least $\epsilon n/8$. Indeed, outside the low class the uniform mass must be at least $\epsilon/2$ for the degree mean to reach $P$. Outside the high class the uniform mass must also be at least $\epsilon/2$, since $P\le1/2$.

If the red density between the classes is at least $P-\epsilon/4$, at least an $\epsilon/4$ fraction of $A$ have red degree fraction into $B$ at least $P-\epsilon/2$. Otherwise the cross density is at most $1-P+\epsilon/4$, and at least an $\epsilon/4$ fraction of $B$ have red degree fraction into $A$ at most $1-P+\epsilon/2$. These bounds follow by averaging variables in $[0,1]$. In the first case interpolate linearly between uniform weights and the uniform measure on $B$, in the second between uniform weights and the uniform measure on $A$. For each indicated target its weighted degree crosses an endpoint of the narrower interval. The absolute slope is at most one. A grid of mesh at most $\epsilon/4$ gives a single interpolation parameter for which a fraction at least $c\epsilon^3$ of all vertices lies in the wider interval. All mixtures have the required atom bound. Symmetry of $H$ makes the same cross density available in both cases.

## Packing both colors against the weights

Set $L=\lfloor\lambda k\rfloor$ and $D=R(L,k)$. In each color, start with residual weights $w$. While at least $D$ vertices carry positive weight, their support has a clique of that color of size $L$, as the whole graph avoids the opposite $K_k$. Subtract from each of its vertices the minimum residual weight in that clique and assign the clique a mass of $L$ times the subtracted amount. At least one vertex is exhausted, so the procedure terminates. The residual mass is at most $8D/(\epsilon n)$.

Normalize the chosen clique masses to give a probability law. Choosing a uniform vertex in the sampled clique has distribution $(w-w_{\rm res})/(1-\sum w_{\rm res})$. The probability of any vertex set differs from its $w$-mass by at most $\sum w_{\rm res}$. Draw one red and one blue $L$-clique independently by their corresponding laws. At a balanced target $v$ the two expected fractions of matching incident edges are within $8D/(\epsilon n)$ of $d_w(v)$ and $1-d_w(v)-w(v)$, respectively. The term $w(v)$ removes the diagonal.

By the finite probability bound for a variable in $[0,1]$, the two realized fractions are both at least their respective means minus $\epsilon$ with probability at least $(\epsilon/(1+\epsilon))^2$. Some pair of cliques therefore has at least $c\epsilon^3(\epsilon/(1+\epsilon))^2 n$ targets meeting these bounds. Choose $\epsilon=k^{-1/4}$. Both the residual mass and maximum atom are $o(\epsilon)$, while the logarithmic cost of the initial target fraction is $O(\log k)$.

Take one root from each clique successively as in the extremal comparison. At step $i$ each remaining target gives a matching fraction at least
$$
 \frac{(P-O(\epsilon)-i/L)(1-P-O(\epsilon)-i/L)}{(1-i/L)^2},
$$
as long as the first factor is positive. The estimate follows by concavity in the target's individual weighted red degree, whose complementary blue degree differs from $1-d_w(v)$ by at most the maximum atom. Choose a pair attaining the average retention at every step. A Riemann sum over $i=0,\ldots,t-1$ proves the claimed curve. All retained sets are nested and can be placed as prefixes of one vertex ordering. [Lean verification of pair selection and the probability estimate](PairedThinning.lean)
