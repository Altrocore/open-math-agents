# The leading coefficient of the Ramsey split count

Fix positive integers $a,b$. Color all edges red or blue. A row marks the vertices in the same two colors and is legal if it has no wholly red-marked red $(a+1)$-clique and no wholly blue-marked blue $(b+1)$-clique. Write $P_{a,b}(m)$ for the largest possible number of legal rows on $m$ vertices and $t=R(a+1,b+1)-1$. We previously determined its polynomial degree $t$. Here we determine what its leading coefficient counts, give two-sided finite estimates, and evaluate it when $a=b=2$. [Degree theorem](SPLIT_PARTITION_GROWTH.md)

A set $S$ is *shattered* if every marking on $S$ extends to a legal row. It is *strongly shattered* if one fixed marking on its complement works for every marking on $S$. Denote by $Q(m)$ the largest possible number of strongly shattered sets of size $t$. Then for all $m\ge t$,
$$
 Q(m)\le P_{a,b}(m)\le Q(m)+\sum_{j=0}^{t-1}\binom mj.
 \tag{1}
$$
There is a constant $C_{a,b}>0$ such that
$$
 \frac{t!Q(m)}{m^t}\ \le\ C_{a,b}\ \le\ \frac{Q(m)}{\binom mt},
 \qquad P_{a,b}(m)=C_{a,b}\binom mt+O_{a,b}(m^{t-1}).
 \tag{2}
$$
In particular the normalized count of top-dimensional faces at $m=t^2$ determines $C_{a,b}$ within a factor of two. On the diagonal, with $a=b=k-1$, the explicit choice $m=16^k$ gives relative error $O(1/k)$ by the binomial Ramsey bound. These relative errors apply to $Q$.

## A common marking for all largest shattered sets

Every shattered set avoids both forbidden cliques by its all-red and all-blue traces, so its order is at most $t$. Now let $S$ be shattered of order exactly $t$. For each $v$ outside $S$, one of two witnesses exists because $S+v$ exceeds the Ramsey maximum. Either the red neighbors of $v$ in $S$ contain a red $a$-clique, or its blue neighbors there contain a blue $b$-clique. If both existed one could mark the first witness red and the second blue. Their vertices are disjoint, and neither mark for $v$ would permit that trace. Thus exactly one witness color occurs.

Fix each outsider to the color opposite its witness. These fixed marks work simultaneously. Otherwise consider a red forbidden clique $X$ under some marking of $S$. Every outsider in $X$ has a blue witness in $S$, disjoint from $X\cap S$ since its edges to that outsider are blue. Prescribe red on $X\cap S$ and blue on the union of these witnesses, then extend this trace by shattering. Each outsider in $X$ is forced red, a contradiction. Exchanging colors excludes a blue violation. Each outsider's witness also rules out the alternative fixed mark for a full cube. Hence the outside marking of this cube is unique. The set-family sandwich theorem bounds the number of rows between the numbers of strongly shattered and shattered sets, which proves (1). [Shattering sandwich theorem](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.70)

Identify a row with its red-marked set. For legal rows $X,Y$, their directed difference $X\setminus Y$ has both clique bounds, red from $X$ and blue from $Y$. Its cardinality is at most $t$. Take the full cubes for any two top sets $S,U$. Maximize $|X\setminus Y|$ over a row in each cube, then maximize $|Y\setminus X|$ separately. Each coordinate in $S\cap U$ contributes two to the sum of the maxima, each in the symmetric difference contributes one, and a coordinate fixed by both contributes one exactly when the prescribed marks differ. The first two contributions total $2t$. The two maxima are each at most $t$, so there is no disagreement outside $S\cup U$.

If there is a top set, choose a marking $c$ consistent with all prescribed coordinates and arbitrary on coordinates fixed by no top cube. It is legal and belongs to every top cube. Write $R_0,B_0$ for its two sides. A cube through $c$ can vary the vertices of $I\subseteq B_0$ and $J\subseteq R_0$ exactly when $R_0\cup I$ avoids red $(a+1)$-cliques and $B_0\cup J$ avoids blue $(b+1)$-cliques. These are the two worst assignments for the respective colors. The largest eligible sizes $i,j$ therefore sum to $t$. Every largest support arises from an eligible $I,J$ of sizes $i,j$ and every such pair gives a largest support. Lean verifies the outside agreement and common-row steps for any finite collection of full cubes satisfying the directed difference bound. [Lean proof](TopCubeCompatibility.lean)

## Sampling and simultaneous blow-ups

Sampling a uniform $m$-subset of a larger host preserves strong shattering on every contained support. Thus $Q(m)/\binom mt$ is nonincreasing. Write $C_{a,b}$ for its limit. Conversely, take a host attaining $Q(m)$ with common row $c$. Replace every vertex by $L$ copies, coloring their internal edges opposite to its mark in $c$. For each top support select one representative of each of its $t$ groups. Fix every other copy to its original group mark. In any monochromatic matching clique, at most one vertex can come from each group. In the group mark its internal edges have the wrong color, and in the other mark there is at most one representative. The projected marked clique would therefore violate an original legal row of the cube. This proves $Q(Lm)\ge L^tQ(m)$, since different lifted supports are distinct. It also treats arbitrary unequal positive group sizes with the corresponding product of sizes for each support.

For $Q(m)=0$ the lower bound in (2) is immediate. Otherwise let $L$ tend to infinity to get it. Applying it to a $t$-vertex extremizer gives $C_{a,b}\ge t!/t^t$. The ratio of the upper to the lower bound in (2) is one divided by the probability of drawing $t$ distinct elements in $t$ draws with replacement from $m$. The union bound puts this probability at or above $1-\binom t2/m$. The polynomial error term in (2) follows from (1) and $m^t/t!-\binom mt=O_t(m^{t-1})$.


## A cross-threshold bound and the remaining rate

Write $u=\max(a+1,b+1)$. In a host of order $t+q$ every avoiding $t$-set can be found by branching on deleted vertices. Whenever more than $t$ vertices remain, fix a forbidden clique and branch on one of its at most $u$ vertices. An avoiding $t$-set survives at least one branch at every step. After $q$ steps each branch determines only one remaining $t$-set. Consequently
$$
 \frac{t!}{t^t}\le C_{a,b}\le
 \frac{u^q}{\binom{t+q}{q}}\qquad(q\ge1).
 \tag{3}
$$
Taking $q=\lfloor t/(2u)\rfloor\ge1$ gives $C_{a,b}\le 2^{-q}$ since $\binom{t+q}{q}\ge(t/q)^q$. On the diagonal this proves
$$
 \ln(-\ln C_{k-1,k-1})=\ln(R(k,k)-1)+O(\ln k).
 \tag{4}
$$
Indeed $-\ln C$ lies between $\lfloor t/(2k)\rfloor\ln 2$ and $t$, and the classical lower bound makes $t/k$ grow exponentially. In particular $(-\ln C_{k-1,k-1})^{1/k}/R(k,k)^{1/k}\to1$. An independent asymptotic estimate of the coefficients would have to pin down this exponential scale to settle the problem.

More generally put $c>a,d>b$, $h=\min(c-a,d-b)$ and $v=\max(c,d)$. At every $m\ge R(c,d)$ with $m-h\ge t$, a forced red $c$-clique or blue $d$-clique contains at least $h$ vertices omitted by each eligible $t$-set. Branching on those vertices and restricting their canonical cube gives
$$
 Q(m)\le\binom vh Q(m-h).
$$
A transfer at the level of rows comes from projecting off one pivot. A projected row counted twice must be legal with caps $(a-1,b)$ on its red neighborhood and $(a,b-1)$ on its blue neighborhood. Hence
$$
 P_{a,b}(m)\le P_{a,b}(m-1)+
 \max_{x+y=m-1}P_{a-1,b}(x)P_{a,b-1}(y),
$$
where a zero cap permits no vertex of that mark. On growth exponents alone this gives the usual binomial Ramsey recursion.

There is an obstruction to deducing that most of a host with many large-cap rows admits a smaller-cap row. Start with a true extremizer on $t$ vertices for $(a,b)$ and blow each vertex up to a red clique of order $L$. Choosing one red mark per group gives $L^t$ large-cap rows. If a restriction admits caps $(c',d')$, each group retaining more than $c'$ vertices must contribute a blue mark. The indices of these groups have red cap at most $a$ in the original extremizer and blue cap at most $d'$ by the marks. Thus at least $(t-[R(a+1,d'+1)-1])(L-c')$ vertices must be deleted when $L\ge c'$, $d'\le b$. If $1\le d'\le b/2$, joining two smaller extremizers with blue cross edges shows $t\ge 2[R(a+1,d'+1)-1]$. The forced deletion fraction is then at least $(1-c'/L)/2$.

At consecutive thresholds a host with the full upper growth exponent can have vanishing fractional retention. A positive proportion of the leading term guarantees a linear homogeneous subset. The unrestricted retention problem agrees with the Erdős–Rogers function up to an additive constant. [Consecutive restrictions and their sharpness](CONSECUTIVE_SPLIT_RETENTION.md)

## Exact triangle case

For $a=b=2$ the largest shattered sets have order five. Every five-vertex coloring avoiding both triangles is a pentagon in each color. Indeed both color degrees at every vertex must be two, since three neighbors of one color would form a triangle in the other. Let $\operatorname{ex}(m,C_5,K_3)$ be the largest number of pentagons in a triangle-free graph of order $m$. For every $m\ge5$,
$$
 Q(m)=\operatorname{ex}(m,C_5,K_3),\qquad
 P_{2,2}(m)=\frac{m^5}{3125}+O(m^4).
 \tag{5}
$$

For the lower bound take a triangle-free graph as the blue edges and default every vertex to blue. Any pentagon is induced and its red complement on those five vertices is also a pentagon. It is therefore strongly shattered.

For the upper bound use the factorization through $c$. The smaller of $i,j$ is $h\le2$. If $h=0$, the larger side itself has no triangle in its default color and all top sets lie there. For $h=1$ the number of eligible small-side supports is at most the order $p$ of that side. For $h=2$, fix one eligible triple on the other side. Each eligible pair must complete it to a pentagon. In red the triple is either a three-vertex path or a single edge and an isolated vertex. In the path case the missing vertices are adjacent to distinct ends in the triple. In the single-edge case they are adjacent to the isolated vertex and distinct ends of the edge. In each case the two missing vertices come from two disjoint neighborhood types. There are at most $\lfloor p^2/4\rfloor$ eligible pairs.

Fix one eligible small-side support and retain every vertex of the larger side. This graph is triangle-free in the larger side's default color by eligibility of that support. Replace its $h$ small-side vertices by groups as equal as possible of total size $p$, with internal edges opposite to the larger side's default color. This graph on $m$ vertices remains triangle-free in the default color. For each eligible support on the larger side, every transversal of the $h$ groups completes it to a pentagon. There are at least as many such transversals as eligible small-side supports by the preceding bounds. Hence the graph has at least as many pentagons as the original host had top supports. The case $h=0$ only requires padding the larger side with isolated vertices in the triangle-free color.

The sharp pentagon theorem gives at most $(m/5)^5$ pentagons. A balanced blow-up of $C_5$ gives $(m/5)^5+O(m^4)$, proving (5) using (1). In particular the normalized coefficient is $C_{2,2}=5!/5^5=24/625$. For $m\ge9$ Lidický and Pfender's exact result gives $Q(5l+r)=l^{5-r}(l+1)^r$, $0\le r<5$. [Grzesik](https://arxiv.org/abs/1102.0962) · [Hatami, Hladký, Král', Norine and Razborov](https://arxiv.org/abs/1102.1634) · [Lidický and Pfender](https://arxiv.org/abs/1712.08869)

The finite replay enumerates all graph isomorphism classes through order six and directly computes the legal rows and their supports. On six vertices it finds 52 legal rows in the best host and at most two largest supports. On two 11-vertex hosts with different default colors it checks all 48 predicted supports in each. Reversing one internal edge in the first host preserves all 48 induced pentagons and leaves only 32 largest supports. [Executable replay](verify_split_faces.py)
