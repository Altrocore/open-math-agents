# Correlated joins of two different Ramsey colorings

Write $M_k=R(k,k)-1$ and use natural logarithms. Fix $0<w\le1/2$, $0<\alpha$, and $0<\gamma,\lambda<1$ with $\gamma+\lambda>1$. Set
$$
\xi=\log(1/w),\qquad
a_1=\alpha-H(\gamma,1),\qquad a_2=\alpha(1-\lambda),\qquad
H(x,1)=(1+x)\log(1+x)-x\log x.
$$

Let $k$ tend to infinity through records of $\log M_k-\alpha k$ among indices $2,\ldots,k$. Take any two monochromatic-$K_k$-avoiding colorings on $n_1,n_2\ge M_k e^{-o(k)}$ vertices and preserve their interiors. Each random cross edge has probability at least $w$ of each color. Assume the cross colors have a dependency graph $\Gamma$ in the strong sense that disjoint collections with no dependency between them have independent color vectors. Write $B=(n_1n_2)^{-1}\sum_e(1+\deg_\Gamma(e))$.

**Theorem.** If
$$
\limsup\frac{\log B}{k}
<
\min\left\{
a_1,\ a_2,\frac{a_1\gamma+a_2\lambda-\xi\gamma\lambda}{\max(\gamma,\lambda)}
\right\},                                                        \tag{1}
$$
then with probability at least $1-\exp[-\exp(\Omega(k))]$ the join contains $e^{\Omega(k)}$ vertex-disjoint monochromatic cliques of size $\lfloor\gamma k\rfloor+\lfloor\lambda k\rfloor$, all of one color. The estimates are uniform with fixed slack in (1) and a fixed uniform sublinear deficit bound for the two block orders. The interiors may favor opposite colors. [Unequal cliques for independent crossings](RECORD_GLUING_UNEQUAL.md) · [Smoothing and packing for identical interiors](DEPENDENT_JOINS.md)

## Smoothing in the same color

Temporarily take two pools of equal order $n$, and put $r=\lfloor\gamma k\rfloor$, $h=\lfloor\lambda k\rfloor$, $L_1=R(r,k)$, $L_2=R(h,h)$ and $A_i=\log(n/L_i)$. Assume $A_i\ge\Omega(k)$. Use the robust-color smoothing from the identical-interior argument on the second pool to select a color $c$ and a law on $h$-cliques of color $c$.

Use the same smoothing on the first pool with sample probability $p_1=4L_1/n$. Here the color $c$ is specified. For any mask deleting at most $\lfloor n/16\rfloor$ vertices and prohibiting at most $\lfloor n^2/(1024L_1)\rfloor$ pairs, the sample has at least $2L_1$ undeleted vertices with probability $1-o(1)$. The expected number of sampled prohibited pairs is at most $L_1/64$. With probability greater than $2/3$, deleting one endpoint per sampled prohibited pair leaves at least $L_1$ vertices. They contain a $c$-colored $K_r$ because the opposite color has no $K_k$. Hence the same finite minimax argument applies with this color fixed. In each pool $i$, putting $s_1=r$, $s_2=h$ and $p_i=4L_i/n$, the resulting law satisfies
$$
\Pr(v\in C_i)\le\frac{16s_i}{n},\qquad
\Pr(u,v\in C_i)\le\frac{1024\binom{s_i}2 L_i}{n^2},\qquad
\Pr(S\subseteq C_i)\le3p_i^{|S|}.
$$

## Bounding dependent witnesses

Draw the two cliques independently and let $b_U$ be the mass of their rectangle of cross cells $U$. Write $B_0$ for the average closed dependency degree in these pools. By the vertex and pair bounds, the total mass of rectangles with an internal dependency is at most
$$
O(k^4)B_0(e^{-A_1}+e^{-A_2}+e^{-A_1-A_2}).
$$
Indeed two distinct dependent cells share a row, share a column, or have both endpoints distinct, and there are at most $n^2 B_0$ ordered dependency pairs. The expected sum of closed degrees within a rectangle is at most $256rh B_0$. Discard rectangles where this sum exceeds $K=1024rh B_0$, at a cost of at most $1/4$ of the mass. If $\min_i A_i-\log B_0\ge\Omega(k)$, the internal-dependency loss is $o(1)$, leaving total mass at least $1/2$.

For each retained $U$, denote the event that all its cells have color $c$ by $E_U$, with probability $P_U>0$. Fix one retained $U$, and let $F$ be the union of the closed dependency neighborhoods of its cells, with at most $K$ edges. A second retained rectangle $V$ has independent success events if $V\cap F$ is empty. Otherwise independence of cells within $V$ and independence of $V\setminus F$ from $U$ give
$$
\frac{\Pr(E_U\cap E_V)}{P_UP_V}\le w^{-|V\cap F|}.
$$
If $V\cap F$ is incident to $i$ row and $j$ column vertices and has maximum matching size $z$, it has at most $\max(i,j)z$ edges. The complete bipartite graph on those endpoints partitions into $\max(i,j)$ matchings by padding to a square and using cyclic shifts. Also $V\cap F$ has an edge cover of size $i+j-z$, obtained by extending a maximum matching with one incident edge per unmatched vertex. Hence the mass of such $V$ is at most $9K^{i+j-z}p_1^ip_2^j$, by counting ordered edge covers in $F$ and using the two all-subset bounds. The normalized joint contribution is bounded by nine times the exponential of
$$
-A_1i-A_2j+\log K(i+j)+(\xi\max(i,j)-\log K)z+(i+j)\log4.
$$
If the coefficient of $z$ is nonpositive, the two individual margins $A_i-\log B_0\ge\Omega(k)$ suffice for a saving $\Omega(k)(i+j)$. Otherwise use $z\le\min(i,j)$. The resulting exponent, up to $O(i+j)$, is at most
$$
-A_1i-A_2j+\xi ij+\log K\max(i,j).
$$
Its negative is separately concave on $[0,r]\times[0,h]$. If
$$
A_1r+A_2h-\xi rh-\log B_0\max(r,h)\ge\Omega(k^2),                 \tag{2}
$$
the three nonzero corners still have nonnegative values after subtracting a sufficiently small positive multiple of $k(i+j)$. Here $\log K=\log B_0+O(\log k)$. Separate concavity gives that same saving throughout the rectangle. Summing over the polynomially many $i,j,z$ gives, for each retained $U$,
$$
\sum_{V:V\cap F\ne\emptyset} b_V
          \frac{\Pr(E_U\cap E_V)}{P_UP_V}
\le
\sum_{V:V\cap F\ne\emptyset} b_Vw^{-|V\cap F|}
\le\varepsilon_k=e^{-ck}                                           \tag{3}
$$
for some fixed $c>0$ and all sufficiently large $k$. Both sums run over retained rectangles and include $V=U$. The first diagonal contribution is $b_U/P_U$, so it also satisfies this bound.

## A doubly exponential tail

Give each retained rectangle a private independent activation coin with probability $z_k b_U/P_U$, where $z_k=\varepsilon_k^{-1/2}$. This is at most $z_k\varepsilon_k<1$. A witness now requires both activation and $E_U$. Two distinct witnesses are adjacent in their dependency graph if their cross-cell sets overlap or have a dependency edge between them. The graph is valid for collections of witness indicators by the strong cross-cell dependency hypothesis and independence of the private coins.

Write $\mu$ for the sum of witness probabilities, $\delta$ for the maximum sum of witness probabilities over one witness's neighbors, and $\Delta$ for the sum of joint witness probabilities over unordered neighboring pairs. The total retained mass gives $\mu\ge z_k/2$. Each witness has probability $z_k b_U$. Since $w^{-|V\cap F|}\ge1$, the second sum in (3) gives $\delta\le z_k\varepsilon_k$. The first sum in (3), multiplied by $z_k^2 b_U$ and summed over $U$, gives $\Delta\le z_k^2\varepsilon_k$. Suen's inequality bounds the probability of no activated witness by
$$
\exp(-\mu+\Delta e^{2\delta})
\le \exp(-z_k/2+z_k^2\varepsilon_k e^{2z_k\varepsilon_k})
=\exp[-\exp(\Omega(k))].
$$
Absence of a crossing clique implies absence of an activated witness. [Janson, *New versions of Suen's correlation inequality*](https://onlinelibrary.wiley.com/doi/pdf/10.1002/%28SICI%291098-2418%28199810/12%2913%3A3/4%3C467%3A%3AAID-RSA15%3E3.0.CO%3B2-W)

## Disjoint cliques at the record indices

Restrict the pools to equal order first, then split each into $\lfloor e^{\eta k}\rfloor$ equal groups, dropping the rounding remainder, for a sufficiently small fixed $\eta>0$. The matched groups have order $n\ge M_k e^{-(\eta+o(1))k}$. The record bound for $L_2$ and the binomial bound for $L_1$ give $A_i\ge(a_i-\eta-o(1))k$. For every matched pair the closed-degree sum is at most the original sum, so
$$
\log B_0\le\log B+(2\eta+o(1))k.
$$
Strictness in (1) allows $\eta$ small enough for both individual margins and (2), including integer rounding. The failure bound is uniform over all matched pairs. A union bound over $\lfloor e^{\eta k}\rfloor$ pairs shows that all succeed with probability $1-\exp[-\exp(\Omega(k))]$. At least half of the pairs supply the same color, giving the packing.

In particular, for $B=e^{o(k)}$ and $2\alpha>\xi$, choose small fixed $\gamma>0$ and first set $\lambda=1-\gamma$. Then the third numerator in (1) is
$$
\gamma\,[\alpha(2-\gamma)-H(\gamma,1)-(1-\gamma)\xi]>0,
$$
and $a_1,a_2>0$. Increasing $\lambda$ slightly preserves all strict inequalities and makes the clique larger than $k$. For fair marginals this applies to any $\alpha>\log\sqrt2$. The estimate controls the probability of successful joins under the stipulated dependence model. It leaves open deterministic completions and the unrestricted diagonal root.


## A criterion for the classical diagonal root

The theorem and the criterion below also hold under the singleton-versus-joint-vector definition of local dependence. The weighted overlap row bound is uniform in the first retained rectangle and includes the diagonal. The clean-witness lemma therefore supplies the same doubly exponential tail at once. [Lower-tail proof](CLEAN_WITNESS_TAIL.md)

The convergence $R(k,k)^{1/k}\to\sqrt2$ is equivalent to the following statement. For every sufficiently large $k$, there are two $K_k$-avoiding interiors, each of order $M_k e^{-o(k)}$, and a law for their cross colors with fair marginals and a strong dependency graph of average closed degree $B=e^{o(k)}$, such that the probability of avoiding a monochromatic $K_{k+s_k}$ is at least $\exp[-\exp(o(k))]$ for some nonnegative integers $s_k=o(k)$. The law may depend on the two selected interiors.

If the root tends to $\sqrt2$, use the independent fair construction on two blocks of order $\lfloor2^{k/2}\rfloor$. A fair coloring on their union avoids monochromatic $K_k$ with probability $1-o(1)$ by the first moment. Conditioning on a pair of interiors with success probability at least this average gives the claim with $B=1$ and $s_k=0$. Positive conditional success ensures both interiors are $K_k$-avoiding.

Conversely, failure of convergence to $\sqrt2$ and the classical lower bound give $\limsup k^{-1}\log M_k>\log\sqrt2$. Choose $\alpha$ strictly between these rates. There are infinitely many $\alpha$-records since $\log M_k-\alpha k$ is unbounded above. The theorem with fair marginals gives a fixed proportional increase in clique size on those records, uniformly over the specified pairs and laws under their sublinear bounds. The probability of avoiding $K_{k+s_k}$ is then at most $\exp[-\exp(\Omega(k))]$, contradicting the assumed lower bound. [Independent-crossing criterion](RECORD_GLUING_UNEQUAL.md#an-equivalent-test-for-the-candidate-answer)
