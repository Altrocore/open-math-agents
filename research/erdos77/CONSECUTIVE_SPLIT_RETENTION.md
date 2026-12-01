# Retaining a legal marking when the clique threshold drops

Call a red-blue vertex marking legal at threshold $k$ if there is no red-marked red $K_k$ and no blue-marked blue $K_k$. For $2\le j<k$ let $D_{j,k}(m)$ be the minimum, over $m$-vertex edge colorings admitting at least one legal marking at $k$, of the largest number of vertices admitting a legal marking at $j$. A new marking can be chosen on the retained vertices.

Let $f_{j,k}(m)$ be the classical Erdős–Rogers function, the minimum over $K_k$-free graphs on $m$ vertices of the largest size of a $K_j$-free induced subset. Then at every order
$$
 f_{j,k}(m)\le D_{j,k}(m)\le f_{j,k}(m)+R(j,k)-1.
 \tag{1}
$$
In particular the difference is bounded independently of $m$, and the additive term is attained at $(j,k,m)=(2,3,5)$. If the upper marking is specified as input and the lower marking must be inherited, the analogous minimum is exactly $f_{j,k}(m)$.

For the lower bound, take any legal marking at $k$. Make a single graph by retaining the red edges between red-marked vertices and the blue edges between blue-marked vertices. Its two sides are disjoint and it is $K_k$-free. It has a $K_j$-free induced set of order at least $f_{j,k}(m)$. The original marks on this set are legal at $j$. For the upper bound take an optimal $K_k$-free graph for $f_{j,k}(m)$ as the blue edges and give every vertex a blue mark. In any lower marking on a retained set the blue side has at most $f_{j,k}(m)$ vertices. The red side avoids a red $K_j$ and a blue $K_k$, so has at most $R(j,k)-1$ vertices. If the marks must remain blue, the first term alone is exact.

For consecutive thresholds and fixed $k\ge3$, (1) transfers the estimate $D_{k-1,k}(m)=\Theta_k(\sqrt{m\ln m})$ from the Erdős–Rogers theorem of Morris, Sahasrabudhe and Verstraëte. The construction below only needs the weaker $m^{1/2+o(1)}$ upper bound. These statements about $m\to\infty$ keep $k$ fixed. [Morris, Sahasrabudhe and Verstraëte, 2026 preprint](https://arxiv.org/abs/2607.16118) · [Earlier upper bound of Dudek, Retter and Rödl for $k\ge4$](https://arxiv.org/abs/1309.4521)

## What many upper markings guarantee

Write $t=M_k=R(k,k)-1$. Let $P_H$ be the number of legal upper markings of a given host $H$, $Q_H$ its number of strongly shattered $t$-sets, and $h(H)$ its largest monochromatic clique order. A strongly shattered set admits every assignment of its own marks under one fixed choice on its complement. For $m\ge t$,
$$
 P_H\le \sum_{d=0}^{t-1}\binom md+
 \frac{1}{t}\binom m{t-1}\binom{t-1}{k-2}h(H).
 \tag{2}
$$
A homogeneous clique admits a legal marking at every $j\ge2$ by marking its vertices in the opposite color. Thus (2) is also a lower bound on how many vertices can be retained given the upper row count.

To prove (2), the shattering bound already gives $P_H\le Q_H+\sum_{d<t}\binom md$. If $Q_H>0$, use the common marking for all the largest cubes. Fix a $(t-1)$-set $D$ and consider the vertices $x$ whose addition makes a strongly shattered $t$-set. All such $x$ have the same default mark $c$, since each full support adds the same numbers of vertices from the two sides of the common marking. The coloring on $D+x$ attains the true Ramsey maximum at $k$. In it $x$ belongs to a $c$-colored $(k-1)$-clique. Otherwise duplicate $x$, replicating its incident colors and giving the new edge color $c$, to obtain a larger avoider.

Consequently each candidate $x$ has a $(k-2)$-clique $A\subseteq D$ in color $c$ to which it is completely joined in $c$. Group candidates by one such $A$. Distinct $x,y$ in the same group must have edge opposite to $c$. The cube on $D+x$ permits every vertex of $D+x$ to be marked $c$ while $y$ retains its default mark $c$; a $c$-edge $xy$ would make $A+x+y$ a forbidden matching clique. Each group therefore has at most $h(H)$ members. Sum over all $D$ and divide by $t$, since each support was counted once for each omitted vertex. [Common marking and counting bounds](SPLIT_FACE_COUNTS.md) · [Formal common-marking lemma](TopCubeCompatibility.lean)

At each fixed $k$, $P_H\ge\delta m^t$ for fixed $\delta>0$ therefore guarantees a homogeneous set occupying a positive fraction of the host. Even the weaker $P_H=m^{t-o(1)}$ forces a homogeneous set, and hence a legal lower marking, on $m^{1-o(1)}$ vertices.

The latter conclusion cannot be strengthened to a positive fraction. Take any $g(m)\to\infty$ with $\ln g(m)=o(\ln m)$, put $u=\lfloor m/g(m)\rfloor$, and use an edge coloring on $u$ vertices that maximizes the number of upper rows. Its number of rows is $\Theta_k(u^t)$. On the remaining $m-u$ vertices use the all-blue-marked Erdős–Rogers example from (1) with $j=k-1$. Color every edge between the two parts red. Every legal row on the first part extends by marking the second part blue. Altogether the count has the optimal exponent $t$. Yet every induced subset admitting a lower marking has order at most
$$
 u + O_k(\sqrt{m\ln m})+R(k-1,k)-1=o(m).
$$
The first part alone gives a homogeneous set of order $\Omega_k(u)$ by (2). Hence the maximum lower-markable order in this example is $\Theta_k(m/g(m))$. This realizes every such rate of vanishing fractional retention. This distinction between the leading proportion and the polynomial exponent obstructs a consecutive-threshold argument based only on the degrees of the split counts.

## Restrictions of a true extremizer

There is a separate obstruction using only blow-ups of actual largest colorings. Take a $k$-extremizer $H$ on $t=M_k$ vertices. Let $b$ and $r$ be the maximum sizes of blue-$K_j$-free and red-$K_j$-free subsets in $H$. The intersection of any two optimizing sets is a $j$-avoider, so $b+r\le t+M_j$. Choose a color whose maximum $s$ is the smaller of $b,r$. Replace each vertex of $H$ by $L$ clones with all internal edges opposite to the chosen color.

This host has at least $L^t$ upper rows by choosing one exception per clone group to a uniform default marking in the chosen color. In any lower-markable restriction a group retaining at least $j$ vertices must contain a vertex marked in the chosen color, because its internal color is the opposite one. The indices of these groups avoid a $K_j$ in the chosen color and hence number at most $s$. Conversely, retaining all vertices of $s$ such groups and marking them in the chosen color works. The limiting retained fraction as $L\to\infty$ is exactly $s/t$ and satisfies
$$
 \frac{s}{t}\le \frac12\left(1+\frac{M_j}{M_k}\right).
$$
With $j=k-1$, whenever $M_k/M_{k-1}\ge4/3$ this forces deletion of at least one eighth of the vertices in the limit. Such indices have positive lower density. Indeed the ratios are bounded above by an absolute $B$ while $\liminf k^{-1}\ln M_k\ge\ln\sqrt2$. Telescoping the logs gives a lower density at least $(\ln\sqrt2-\ln(4/3))/(\ln B-\ln(4/3))$. The constructive bounds above leave both the convergence and the value asked for in Erdős 77 open. [Conlon, Fox and Sudakov, Lemma 5.5 and its consequence for complete graphs](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

The exhaustive replay at $(j,k)=(2,3)$ gives $f=(1,1,2,2,2,3)$ and $D=(1,2,3,3,4,4)$ for orders one through six. The difference is two at order five, equal to $R(2,3)-1$. [Executable replay](verify_split_faces.py)

## A sharp bound inside actual Ramsey colorings

Let an upper host $H$ avoid red $K_{A+1}$ and blue $K_{B+1}$. Write $N(a,b)=R(a+1,b+1)-1$. Suppose a set $S$ is strongly shattered at caps $(a,b)$ on an induced subgraph $U$ of this host. Then
$$
 |U|+|S|\le N(a,B)+N(A,b).
 \tag{3}
$$
Indeed set every free vertex red and keep the fixed red vertices. Their union avoids the smaller red clique by legality and the larger blue clique by the upper host condition. Its order is at most $N(a,B)$. Setting every free vertex blue gives the bound $N(A,b)$ for the fixed blue vertices together with $S$. Adding counts every vertex in $U$ once and each vertex of $S$ once more. For $|S|=N(a,b)$ ordinary shattering already implies strong shattering. In particular if $|U|>N(a,B)+N(A,b)-N(a,b)$, the number of legal rows on $U$ is at most $\sum_{d<N(a,b)}\binom{|U|}{d}$ by the sandwich theorem.

There is a version when only two opposite traces on $S$ are needed. Let $X$ be a legal red-mark set containing $S$ and $Y$ one disjoint from $S$. As before $|X|\le N(a,B)$ and $|U\setminus Y|\le N(A,b)$. Since $|X|-|Y|=|X\setminus Y|-|Y\setminus X|$, these bounds give
$$
 |Y\setminus X|\ge |U|+|S|-N(a,B)-N(A,b).
$$
Every vertex counted on the left is outside $S$ and must switch in the reverse direction. This quantity measures how much the surrounding marking must be allowed to change even to realize the two constant assignments. Fixed surroundings give (3).

For the diagonal step from a true $k$-extremizer to threshold $k-1$, deleting any single vertex always gives at least one legal lower marking. Mark each survivor by the color of its edge to the deleted vertex. At the original maximum a lower marking on the entire host would extend it at threshold $k$, so one is the minimum number of deletions for this task.

If instead all markings of a set of $M_{k-1}$ vertices are to be realizable, (3) shows that the required number of deletions is at least
$$
 M_k+M_{k-1}-2\big(R(k-1,k)-1\big).
 \tag{4}
$$
This is a finite comparison between three actual Ramsey numbers. It can apply even when their relative asymptotics are unknown.

At $k=4$ the bound is $17+5-2\cdot8=6$, and it is attained in Paley(17). Color an edge red when its nonzero difference is a quadratic residue modulo 17. Deleting vertex zero gives exactly one legal marking at the triangle threshold on the other 16 vertices. For a shattered five-set the largest possible retained order is 11. To see attainment, fix the induced pentagon $S=\{0,1,3,7,8\}$. The outsider witness test in the [common marking proof](SPLIT_FACE_COUNTS.md) excludes three vertices and gives unique default colors to the other nine. Among each of the two default classes one can retain three vertices with no matching triangle on their union with $S$. The two choices are independent since all other vertices of a matching clique must have the same mark. For instance keep vertices $5,9,16$ fixed blue and $12,14,15$ fixed red. This realizes all $2^5$ assignments on $S$ in an 11-vertex restriction. All 272 induced pentagons are in its orbit under the affine maps $x\mapsto ax+b$ allowing color exchange. The replay checks the orbit, the retained sizes in both colors and the marked 16-vertex restriction. [Finite verification](verify_split_faces.py)

At $k=5$, equation (3) bounds the retained order by $2(R(4,5)-1)-17=31$, so a 42-vertex $(5,5)$-avoider would need at least 11 deletions for such a 17-set. In the 328 known 42-vertex colorings in McKay’s tested file the largest induced $(4,4)$-avoiders have order 14 or 15, which precludes a 17-set even after arbitrary deletions. [Catalogue, witnesses and exhaustive exclusion](CONSECUTIVE_RESTRICTIONS.md)
