# Counting admissible rows recovers the diagonal Ramsey numbers

For an edge coloring $T$ on $m$ vertices, a row assigns each vertex a red or blue mark. Its red cap is the largest red clique consisting entirely of red-marked vertices. Define the blue cap similarly. Write $P_{a,b}(m)$ for the maximum, over all such $T$, of the number of rows with red cap at most $a$ and blue cap at most $b$. Equivalently we are counting ordered generalized split partitions; Gyárfás studied the critical graphs for existence of such partitions. [Gyárfás, *Generalized Split Graphs and Ramsey Numbers*](https://www.renyi.hu/~gyarfas/Cikkek/84_gensplitramsey.pdf)

**Exact growth exponent.** For fixed $a,b\ge1$, put $t=R(a+1,b+1)-1$. For $m\ge t$,
$$
 \lfloor m/t\rfloor^t\ \le\ P_{a,b}(m)\ \le\ \sum_{j=0}^t\binom mj .
$$
In particular $\lim_{m\to\infty}\ln P_{a,b}(m)/\ln m=t$.

Represent a row by the set of its red marks. If a set $S$ is shattered (every subset occurs as the trace on $S$ of some allowed row), take a row making $S$ entirely red and another making $S$ entirely blue. This proves that $S$ contains neither a red $(a+1)$-clique nor a blue $(b+1)$-clique. Thus $|S|\le t$ and the upper bound is the Sauer–Shelah inequality. For the lower bound take a coloring on $t$ vertices attaining the two caps. Replace its vertices by balanced red cliques, inheriting all colors between distinct groups. Choose exactly one red-marked vertex from each group. A wholly red-marked red clique projects injectively to a red clique of the original coloring. A blue clique also projects injectively because each group is internally red. The choices are independent and give the claimed number of rows. Lean checks the shattered-set implication and the finite binomial upper bound in the equal-cap case. [Formal lemmas](StarShattering.lean) · [Sauer’s inequality](https://doi.org/10.1016/0097-3165(72)90019-2)

The two inequalities control varying $a,b$ as well. For example, if $d_k=8^k$ and $t=M_k=R(k,k)-1$, then
$$
 \ln P_{k-1,k-1}(d_k)=t\big[\ln(d_k/t)+O(1)\big].
$$
Indeed $d_k/t\ge2^k$ by the binomial Ramsey bound and the upper sum is at most $(e d_k/t)^t$ (for example by the binomial generating function). Hence the $k$th root of this log count divided by $R(k,k)^{1/k}$ tends to one. Either side still requires quantitative estimation.

The normalized leading coefficient exists and recovers the upper and lower exponential Ramsey rates. For matching triangle caps its value is $24/625$. [Proof, pentagon characterization and finite checks](SPLIT_FACE_COUNTS.md)

## Optimal number of added vertices for a prescribed clique allowance

Call a $k$-avoiding seed saturated if no one-vertex extension at this threshold exists. For fixed $s\ge2$, let $g_s(k)$ be the least bound on the number of added vertices that works for **every** saturated $k$-avoiding seed, under all three requirements below.

1. Preserve the seed as an induced coloring and make the full coloring asymmetric.
2. Avoid monochromatic $K_{k+s}$ in the full coloring.
3. For each old vertex, its row to the new vertices has both matching caps at most $s$.

The third condition bounds the contribution of new vertices to any monochromatic clique meeting the seed; it is an explicit hypothesis of the lower bound. Write $t=M_{s+1}$. Then, as $k\to\infty$ at fixed $s$,
$$
                         g_s(k)=\Theta_s(k^{1/t}).
$$
In particular the exponent at allowance two is exactly $1/5$. At allowance three it is $1/17$.

**Lower bound.** Take $k-1$ disjoint red cliques of size $k-1$, with all cross edges blue. This seed is saturated: a proposed vertex either sees a whole red group in red or has a blue neighbor in every group. Within one group the old vertices are twins, so their rows to the new vertices must all be different to prevent transpositions. With $m$ new vertices the row count theorem gives $k-1\le P_{s,s}(m)=O_s(m^t)$. This also shows $m\ge\log_2(k-1)$ even with no cap on the rows.

**Upper bound.** Take $t$ groups of tags $T_i$ of distinct sizes $q_i=d+i$, $1\le i\le t$, where $d=\lceil (2k)^{1/t}\rceil$. Color every group red and use an extremal $(s+1)$-avoider as the template for edges between groups. As above, a row choosing one red tag per group has both matching caps at most $s$. The product of the sizes gives at least $2k$ distinct rows. Assign one to each pivot depth of the seed. These depths distinguish the old vertices and use at most $2k-3$ values. All old vertices have red degree at least $k-2$ by saturation. [Pivot labels and the cloning argument](ASYMMETRIC_RAMSEY_ORDERS.md)

Add a red clique $B$ whose edges to the old graph are blue. For each $T_i$, use a subset $B_i$ of beacons that see all other tag groups in red. Index the beacons in $B_i$ by the following distinct red neighborhoods **within** $T_i$: the singletons, the edge pairs of the rigid three-arm tree with path lengths $1,2,q_i-4$, and all cyclic intervals of each length $3,4,\ldots,s+3$ in a fixed cyclic order of the tags. For large $k$ at fixed $s$, all lengths are less than $q_i$. Thus $|B_i|=(s+3)q_i-1$. A tag belongs to at most $1+3+\sum_{j=3}^{s+3}j$ of these red neighborhoods. It therefore misses, in red, more than $s(d+t)$ beacons from its own group for sufficiently large $k$.

A red clique of tags uses at most $s$ groups and has order at most $s(d+t)$. Consequently a red clique of new vertices containing a tag has order strictly below $|B|$. No beacon has red degree greater than the number of new vertices, which is $O_s(d)=o(k)$. Among the vertices of red degree at most the number of new vertices there are no old vertices, and $B$ is the unique red $|B|$-clique. All tags have a red neighbor in $B$ and all old vertices see it entirely in blue. The three parts are thus intrinsically recognizable.

The bipartite blue incidence graph between beacons and tags has exactly the components $B_i\cup T_i$. Inside such a component the singleton-support beacons are blue to all but their named tag, connecting all the tags, and every beacon has a blue neighbor. The distinct component sizes $(s+4)q_i-1$ identify every group. The two-element red supports in each component recover its rigid tree, fixing the tags pointwise; the distinct red supports then fix its beacons. Finally the tag rows recover all pivot depths, forcing the identity on the old graph.

A matching red clique in an old row uses only tags. A matching blue clique using a beacon can use other vertices only from a single red tag group, hence has size at most two. The caps for rows using only tags were proved above. The new-only graph has $O_s(d)<k$ vertices, completing the construction. In particular every true $k$-extremizer can be embedded intact in an asymmetric $(k+2)$-avoider with $O(k^{1/5})$ new vertices.

## The allowance needed with only logarithmically many new vertices

Let $b(k)$ be the least $s\ge2$ for which $g_s(k)\le 3\log_2 k$, and write $J(x)=\min\{j\ge2:M_j\ge x\}$. For an absolute $c>0$ and all large $k$,
$$
 J(c\log_2 k)-1\ \le\ b(k)\ \le\ J(\lceil\log_2(2k)\rceil).
$$

For the lower bound the saturated grid again needs at least $k-1$ different rows. Pad the row vectors with zeros to $D=\lfloor3\log_2 k\rfloor$ positions if needed; this preserves their VC dimension. If $M_{s+1}\le c\log_2 k$, Sauer–Shelah bounds their number by $2^{D H_2(M_{s+1}/D)}$, where $H_2$ is binary entropy. For small enough fixed $c$ the exponent is less than $0.9\log_2 k$ for large $k$, a contradiction.

For the upper bound set $u=\lceil\log_2(2k)\rceil$ and $s=J(u)$. Take a tag graph on $u$ vertices from an $s$-avoider so that **all** $2^u$ binary rows have matching caps at most $s-1$. Use different rows for different pivot depths. Add the red clique of $u+5$ beacons from the elementary tree construction, blue to the seed and incident in red to singleton or tree-edge tag sets. The proof identifying the parts and fixing their vertices still applies to arbitrary internal tag colors: each tag sees at most four red beacons, all tags together have at most $u$ vertices, and the old red degrees exceed the new-only order. Adding a beacon can increase the blue row cap by at most one and leaves the red row cap unchanged. The total number of new vertices is $2u+5\le3\log_2 k$ for large $k$.

Consequently
$$
 \limsup_{k\to\infty}\frac{\ln\ln k}{b(k)}
   =\limsup_{j\to\infty}\frac{\ln M_j}{j},\qquad
 \liminf_{k\to\infty}\frac{\ln\ln k}{b(k)}
   =\liminf_{j\to\infty}\frac{\ln M_j}{j}.
$$
To see this, $J(x)=j$ for $M_{j-1}<x\le M_j$. The upper and lower endpoints of $\ln x/j$ on these intervals have the respective upper and lower limits of $\ln M_j/j$. Sampling $x=C\log_2 k$ misses either endpoint by $o(1)$ in $x$ on the appropriate side because successive samples have spacing tending to zero; the integer endpoints are at least one apart. Rounding up the sampled argument gives the same endpoint limits. The constants inside the logarithm and the subtracted one in the inverse threshold do not affect the normalized limits. Thus an explicit limit for this logarithmic-marker problem would give one for Erdős #77 by exponentiation. Its value is open.
