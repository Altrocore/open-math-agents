# Completing a fixed host at the Ramsey threshold

Let $N=M_k=R(k,k)-1$ and $k\ge3$. Fix any labeled red-blue graph $H$ on $N-m$ vertices, $1\le m\le N$. Add $m$ labeled vertices, coloring every new edge independently with equal probabilities. There is an absolute $c>0$ such that
$$
 \Pr[\text{the completed graph avoids monochromatic }K_k]
 \le \min\{1/4,\exp[-c m/\ln(2m)]\}.                              \tag{1}
$$
This bound holds separately for each $H$. An averaged bound later gives a sufficient condition for the Ramsey root to converge to $\sqrt2$.

## Proof by counting vertex covers

First reveal every edge except those incident to one specified new vertex. On the resulting $N-1$ vertex host, identify an admissible star with its set of red neighbors. Any two admissible sets $X,Y$ have a common vertex. Indeed, add both proposed vertices and color their mutual edge red. The resulting graph on $N+1$ vertices contains a monochromatic $K_k$. It must use both new vertices since either one alone gives a valid completion. Its other $k-2\ge1$ vertices lie in $X\cap Y$. Giving the mutual edge the color blue shows that the complements of $X$ and $Y$ also intersect. These statements include $X=Y$.

Let $U$ and $D$ be the upward and downward closures of the admissible stars. Members of $U$ intersect pairwise, and complements of members of $D$ intersect pairwise. Pairing each subset with its complement gives both closures fair measure at most $1/2$. Since $U$ is increasing and $D$ decreasing, Harris's inequality gives $\Pr(U\cap D)\le\Pr(U)\Pr(D)\le1/4$. All admissible stars lie in this intersection. The same bound holds after averaging the revealed edges for every $m$. [Opposite-color clique overlaps, “Two admissible replacements”](OPPOSITE_CLIQUE_OVERLAPS.md#two-admissible-replacements)

For sufficiently large $m$, set
$$
 \ell=\lceil5\log_2(m+1)\rceil,\qquad
 u=\lfloor m/(8\ell)\rfloor,\qquad v=m+u.
$$
Generate $v$ fresh vertices instead, with all new edge colors independent and fair. Call these vertices markers. Retaining a uniformly chosen $m$-subset $S$ of the markers gives exactly the completion law for the avoidance event.

With probability at least $1-\exp[-\Omega(m)]$ there is a set $B$ of at most $u/2$ markers meeting every monochromatic $\ell$-clique of the marker graph. To prove this, take a maximal collection of vertex-disjoint such cliques and let $B$ be its union. The expected number of single cliques is
$$
 \mu=\binom v\ell 2^{1-\binom\ell2}\le2^{-\ell^2/5}
$$
for all sufficiently large $m$, since $v\le2m$ and $\log_2 v\le1+\ell/5$. For any positive integer $a$, the probability of $a$ disjoint cliques is at most $\mu^a$ by counting collections and using independence on disjoint vertex sets. If $|B|>u/2$, take $a=\lfloor u/(2\ell)\rfloor+1$. Then $a\ell^2>u\ell/2\ge m/32$ for sufficiently large $m$, using $u\ge m/(16\ell)$.

Fix a realization having such a $B$. Condition on $X=S\cap B$ and put $W=[v]\setminus B$. The omitted markers in $W$ form a uniform $h$-subset of $W$, where
$$
 h=u-|B\setminus X|,\qquad u/2\le h\le u,\qquad |W|\ge m.
$$
For each monochromatic $K_k$ in the graph on $V(H)\cup X\cup W$, take its intersection with $W$ as a hyperedge. Every hyperedge has size at most $\ell-1$, since its marker vertices form a monochromatic clique and $W$ contains no such $\ell$-clique. An empty hyperedge makes success impossible. Otherwise the completion succeeds exactly when the omitted markers meet all hyperedges. A cover of size less than $h$ would leave more than $N$ vertices avoiding monochromatic $K_k$, which is impossible.

There are at most $\ell^h$ covers of size $h$. Starting with no chosen vertices, select an uncovered hyperedge by any fixed rule and branch on its at most $\ell$ vertices. A cover cannot appear at depth less than $h$, and every size-$h$ cover can be followed along at least one branch to depth $h$. The conditional success probability is consequently at most
$$
 \ell^h/\binom{|W|}{h}\le(\ell h/|W|)^h\le8^{-h}\le8^{-u/2}.
$$
Here $\binom wh\ge(w/h)^h$ follows by multiplying the $h$ successive ratios in the binomial coefficient. Adding the probability of the exceptional marker graphs gives (1) for sufficiently large $m$. Decreasing $c$ covers the finitely many smaller $m$ by the $1/4$ bound.

## Exact check at $R(3,3)-1$

On five vertices every triangle avoider has red degree two at every vertex. Three same-color neighbors would force a triangle in one of the colors. Its red graph is therefore a five-cycle, and that cycle is a valid coloring. The same degree argument rules out six vertices.

For $m=1$, a four-vertex host extends precisely when its red graph is a path on four vertices. The new vertex must join the path endpoints in red and the internal vertices in blue. This gives one of the 16 possible stars, so the exact maximum over hosts is $1/16$. For $m=2$, take a three-vertex host with just one red edge. In a red five-cycle the old isolated vertex must have both new vertices as neighbors. The old edge's endpoints must be matched to those new vertices, giving exactly two of $2^7$ completions. Color reversal handles the other triangle-avoiding host type. The exact pointwise maximum is $1/64$. [Labeled counts at the small thresholds](EXTREMAL_CATALOGUE_COUNTS.md)

## An averaged criterion for the Ramsey root

Write $q_k(v)$ for the fair probability of a $k$-avoider on $v$ vertices and $D_k(v)=-\ln q_k(v)$. Set $q_k(0)=q_k(1)=1$. For a uniformly chosen labeled $k$-avoider on $N-m$ vertices the average success probability is $q_k(N)/q_k(N-m)$. Its negative logarithm satisfies
$$
 J_k(m):=D_k(N)-D_k(N-m)
 \ \ge\ \frac{m(2N-m-1)}{N(N-1)}D_k(N).                         \tag{2}
$$
Indeed $D_k(v)/\binom v2$ is nondecreasing in $v\ge2$. To see this, start with a uniform $k$-avoider on $v$ vertices. Apply the entropy chain rule to the edges in each induced $w$-vertex restriction, conditioning each bit only on earlier edges in that restriction. Conditioning on all earlier edges could only reduce entropy. Each edge occurs in $\binom{v-2}{w-2}$ restrictions, and the entropy of any restriction is at most the logarithm of the number of labeled $w$-vertex avoiders. After dividing by the edge counts, these inequalities give the stated monotonicity for $2\le w\le v$. Taking $v=N$, $w=N-m$ gives (2). For $w\le1$ the formula is equality.

For each fixed $\epsilon>0$, whenever $N\ge(\sqrt2+\epsilon)^k$ at sufficiently large $k$, the supercritical counting bound gives $D_k(N)\ge c_\epsilon N^2/k$. Thus (2) yields $J_k(m)\ge c_\epsilon mN/k$ simultaneously for every $1\le m\le N$. [Supercritical avoidance entropy, equation (1)](AVOIDANCE_ENTROPY.md)

Consequently, suppose $k_i\to\infty$ are increasing integers with $k_{i+1}/k_i\to1$, and some $1\le m_i\le M_{k_i}$ satisfy
$$
 J_{k_i}(m_i)=o\bigl(m_i M_{k_i}/k_i\bigr).
$$
Then $R(k,k)^{1/k}\to\sqrt2$. The preceding inequality bounds the limiting upper root by $\sqrt2$ at the checkpoints, and monotonicity of $M_k$ fills their gaps. The fair first moment gives the matching lower root. Establishing the displayed small-loss hypothesis at sufficiently frequent checkpoints remains open. The pointwise estimate (1) and the averaged estimate (2) are lower bounds on loss.
