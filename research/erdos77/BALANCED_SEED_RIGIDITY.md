# Binary choices in a small maximal Ramsey seed

Let $H$ be a red–blue coloring with no monochromatic $K_{k+1}$, where $k\ge3$. Let $S$ be an inclusion-maximal induced set avoiding monochromatic $K_k$'s, containing disjoint red and blue cliques $A,B$ of order $r=k-1$. Put $E=S\setminus(A\cup B)$, $e=|E|$, and $U=|H\setminus S|>0$. The witness count gives $U\le 2k^2 2^e$. Near equality forces almost all of the $e$ binary choices to be switches between pairs of actual seed vertices. All logarithms below have base two. [Balanced seed counting bound](BALANCED_SEEDS.md)

**Theorem.** Set $\Delta=\log(2k^2 2^e/U)$ and $\lambda=\log(4/3)$. After exchanging colors if necessary, the seed contains a red clique $D$ and $\ell$ disjoint pairs of vertices outside $D$ such that
$$
e-(1+4/\lambda)\Delta\le\ell\le\min(e,r),\qquad |D|+\ell=r.
$$
Each pair is blue and all other edges among these vertices are red. At least $2^{\ell-\Delta}$ distinct transversals consisting of $D$ and one vertex of each pair have **distinct** exterior vertices joined in red to every vertex of their respective transversals.

Label the two vertices of each pair by $0,1$. The represented transversals form a set $P\subseteq\{0,1\}^{\ell}$, colored by the edges between their exterior representatives. On every coordinate face of dimension $d$, the largest red clique in $P$ has at most $d+1$ vertices. Its global blue clique number is at most $k$.

In particular, if $e=\Theta(k)$ and $\log U\ge e-o(k)$, then $\ell=e-o(k)$ and $|P|\ge 2^{\ell-o(k)}$. At the proposed small-seed endpoint $e=(1/2+o(1))k$, this would require a family of $2^{(1/2-o(1))k}$ strings satisfying all the face constraints.

## Extracting the pairs

**Witnesses.** Assign each exterior vertex one seed clique of order $r$ to which it sends the clique's color. Such a witness exists by maximality of $S$. Two vertices assigned to one witness cannot share an edge of its color, since this would give a clique of order $r+2=k+1$. They therefore form a clique of the other color, so each witness receives at most $k$ assignments. There are at least $U/k$ distinct assigned witnesses. A red witness meets $B$ in at most one vertex. Group the red witnesses by this vertex or its absence, and group blue witnesses using $A$ in the same way. One of the $2k$ groups contains at least $2^{e-\Delta}$ distinct witnesses. Call its color red. In this group the trace on $E$ determines the witness. Its $A$-vertices must be precisely those red-adjacent to the chosen trace and the optional vertex of $B$, since adding an omitted compatible vertex would give a red $K_k$ in $S$.

**Removing blue edges in $E$.** Take a maximal matching of blue edges in $E$ of size $m_1$. The two bits at each matched edge exclude the choice of both endpoints, giving at most $2^e(3/4)^{m_1}$ traces. Consequently $m_1\le\Delta/\lambda$. Fix the trace on the $p=2m_1$ endpoints to one pattern occurring in at least $2^{e-p-\Delta}$ witnesses. The remaining $e-p$ vertices of $E$ form a red clique by maximality of the matching.

Let $F$ consist of the seed vertices already fixed as included, namely the chosen trace on those $p$ endpoints and the optional vertex in $B$. Remove the excluded endpoints. Among $A$ and the remaining vertices of $E$, retain only vertices red-complete to $F$. These make two red cliques $L_0,L_1$. Form the bipartite graph $J$ on them whose edges are the blue cross edges. Every remaining witness, after deleting $F$, is an independent set of $J$ of size $r-|F|$. It is maximum because a larger independent set together with $F$ would form a red clique of size at least $k$ in $S$.

**Binary choices in a maximum matching.** Let $M$ be a maximum matching of $J$ of size $v$. By König's bipartite matching theorem every minimum vertex cover has size $v$. The complement of each maximum independent set is such a cover, so it contains exactly one endpoint of each edge of $M$ and no unmatched vertex. All unmatched vertices thus belong to every witness. The remaining witnesses are encoded injectively by $v$ bits, one chosen endpoint of each matched pair. Since $v\le|L_1|\le e-p$, at least $2^{v-\Delta}$ bit strings occur.

Make a graph on the $v$ coordinate indices, joining two whenever some blue edge runs between their pairs. Each such index edge forbids at least one of the four joint choices. A maximal matching of size $m_2$ in this index graph therefore gives at most $2^v(3/4)^{m_2}$ strings, and $m_2\le\Delta/\lambda$. Fix its $u=2m_2$ endpoint coordinates to a most frequent pattern. At least $2^{e-p-\Delta-u}$ witnesses remain, also at least $2^{v-u-\Delta}$. There are no blue edges between distinct unfixed pairs.

Add the unmatched vertices and the endpoints selected by this pattern to $F$. They form a red clique since at least one surviving witness contains them. In each unfixed pair, at least one endpoint is red to all of $F$. If only one is, add that endpoint to $F$ and discard the pair. Such additions cannot rule out a choice in another unfixed pair. Let $D$ be the resulting fixed set and let $\ell$ count the remaining pairs. Every choice of one endpoint per remaining pair is red-complete to $D$ and to all other chosen endpoints. One surviving witness has size $r$, so $|D|+\ell=r$. At most $2^\ell$ strings encode the survivors, giving $\ell\ge e-p-u-\Delta$. As $\ell\le v-u$, at least $2^{\ell-\Delta}$ transversals still occur. Each surviving witness had at least one assigned exterior vertex and every exterior vertex was assigned only once, so choosing one per witness gives distinct representatives.

**Faces.** In a face where $d$ coordinates may vary, the representatives all see $D$ and the $\ell-d$ fixed endpoints in red. Those seed vertices form a red clique of order $r-d$. A red exterior clique of order $d+2$ on that face would create a red $K_{k+1}$. Blue cliques inherit their bound from $H$. In particular, for every $0\le d\le\ell$,
$$
R(d+2,k+1)>|P|/2^{\ell-d}.
$$
Indeed, among the $2^{\ell-d}$ faces parallel to any $d$ selected axes one contains at least this many representatives.

## Constructing a host from a colored family of strings

Conversely, let $P\subseteq\{0,1\}^{\ell}$ be colored with blue clique number at most $k$ and red clique number at most $d+1$ on every $d$-face. Assume $\ell\le k-2$ and put $K=k+1$. There exists a coloring avoiding monochromatic $K_{K+1}$'s with exactly $|P|$ vertices outside a balanced maximal $K$-avoiding seed of size $2K-2+\ell$.

Build $Z$ from $K-1-\ell$ fixed vertices $D$ and $\ell$ pairs. Color the paired edges blue and all remaining edges of $Z$ red. Join each string $x$ in red to $D$ and the endpoint it selects in each pair, and in blue to the other endpoints. For a nonempty red clique $Q$ of strings let $d$ count the coordinates on which its vertices vary. Its common red neighbors in $Z$ form a red clique of size $K-1-d$. The face bound gives $|Q|\le d+1$, so red cliques have size at most $K$. Each string's blue neighbors in $Z$ form a red clique, so a blue clique meeting both $Z$ and $P$ contains at most one vertex from $Z$ and at most $k$ from $P$.

Add a blue clique $B$ of order $K-1$, red-complete to $P$. For every $b\in B$ choose one $d_b\in D$. Color $bd_b$ blue and every other edge from $b$ to $Z$ red. Use at least two different $d_b$, possible since $|D|\ge2$. A red clique containing $b$ remains red after replacing $b$ by $d_b$, because $D$ is red-complete to the rest of $Z\cup P$. Thus it has size at most $K$, and at most $K-1$ when contained in $Z\cup B$. A blue clique meeting both $B$ and $Z$ uses a single $D$-vertex and at most $K-2$ vertices of $B$, and uses no string. Consequently $Z\cup B$ avoids monochromatic $K_K$'s and contains disjoint opposite cliques of order $K-1$. Every string extends its red transversal to a red $K_K$, proving maximality.

There are unconditional examples with a linear number of coordinates. In Bradač's proof of Theorem 1.4 take $s=\ell+1$ and forbid a blue clique of order $k+1$, with $\ell/k\to\gamma\in(0,1)$. The vertices carry pairs of binary vectors $(a_i,b_i)$ of length $\ell$ with $a_i\cdot b_i=1$. In the construction's order, the edge $ij$ for $i<j$ is red when $a_i\cdot b_j=0$. On a red clique the pairing matrix is triangular with nonzero diagonal. Its $b_i$ columns are therefore linearly independent. A coordinate $d$-face is an affine $d$-space, whose linear span has dimension at most $d+1$, giving the face bound. Vertices with the same $b_i$ form a blue clique. Keeping one per column loses a factor of at most $k$. The resulting family satisfies
$$
|P|\ge2^{(\gamma-\gamma^2/2-o(1))k}.
$$
For varying ratios, apply the fixed-ratio theorem with any constant below $1/\gamma$ and then let it increase to $1/\gamma$. At $\gamma=1/2$ this provides exponent $3/8$ for the balanced-seed construction. Reaching the near-equality hypothesis at this aspect requires exponent $1/2$. [Bradač, *Off-diagonal Ramsey numbers*, Lemma 3.1 and Theorem 1.4](https://arxiv.org/html/2605.28793v3#S3)

For any integer sequence $2\le a=o(K)$ there are $(K+1)$-avoiding hosts with balanced maximal $K$-avoiding seeds of size exactly $3K-a-3$. The number of exterior vertices is at least
$$
(1-o(1))\,\frac{K-a}{\mathrm e}\,2^{(K-1)/2-a^2/(2K)}.                    \tag{1}
$$
This also implies the bound with $2(K-a)$ in the denominator of the penalty. For $a=\lfloor\sqrt K\rfloor$, (1) gives at least $(1-o(1))K2^{K/2}/(2\mathrm e)$ exterior vertices. Every sublinear choice preserves the exponential rate $\sqrt2$.

Put $s=K-a$, $\ell=s-1$ and $k=K-1$ in the converse. Then $|D|=a\ge2$ and $2K-2+\ell=3K-a-3$. Bradač's proof of Theorem 1.5 gives an ordered polarity graph on $n_0=\Theta(2^{2\ell})$ vertices with $i_K$ blue $K$-cliques. Write $P_0=n_0\min(1,i_K^{-1/K})$, taking the minimum as $1$ when $i_K=0$. Its penultimate bound, before replacing $K$ by $s$ in the penalty, is
$$
P_0\ge(1-o(1))\,\frac{s}{\mathrm e}\,2^{(K-1)/2-(a^2+5a)/(2K)}.
$$
Since $a/K=o(1)$, this has the prefactor in (1). Let $T$ be the expression on the right of (1) without $1-o(1)$. Sample each vertex independently with probability $p=\min(T,P_0)/n_0$. The expected size is $(1-o(1))T$ and the expected number of blue $K$-cliques is at most one. Each column occurs at most $2^\ell$ times, so the expected number of surviving equal-column pairs is $O(p^2n_0 2^\ell)=O(T^2/2^\ell)$. Here $\log(T^2/2^\ell)=a-a^2/K+O(\log K)=o(K)$ while $\log T=(1/2+o(1))K$. Deleting one vertex per surviving equal-column pair and blue $K$-clique therefore costs $o(T)$ in expectation. Some sample retains at least $(1-o(1))T$ distinct columns, as required. The asymptotic errors are along the chosen sequence $a(K)$. [Bradač, proof of Theorem 1.5](https://arxiv.org/html/2605.28793v3#S3)

## A finite count when $e>k-1$

For $r\ge1$ let $j$ be the remainder of $e$ modulo $r$ and set
$$
T_r(e)=(1+\lfloor e/r\rfloor)^{r-j}(2+\lfloor e/r\rfloor)^j.
$$
Then $U\le 2k^2 T_r(e)$ for $r=k-1$. In a group without an optional vertex the witnesses are $r$-cliques in a $K_{r+1}$-free red graph on at most $r+e$ vertices. Zykov's theorem bounds their number by the product of the part sizes of the balanced complete $r$-partite graph, namely $T_r(e)$. In a group with an optional vertex $b$, some $a\in A$ is blue to $b$, since $A\cup\{b\}$ cannot be a red $K_k$. Red neighbors of $b$ in $A\cup E$ therefore number at most $r-1+e$. They induce a graph of red clique number at most $r-1$, so there are at most $T_{r-1}(e)\le T_r(e)$ possible witnesses. The last inequality follows by adjoining a singleton part to an optimal product. Applying the same count in blue and the assignment load $k$ proves the bound. [Zykov, *On some properties of linear complexes*](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=5974&wshow=paper)

For $e\le r$ this gives $T_r(e)=2^e$. For $r\le e\le2r$ it gives $T_r(e)=2^r(3/2)^{e-r}$. Thus if $\log U/k\to a$ with $1<a<\log 3$, then $\liminf e/k\ge1+(a-1)/\log(3/2)$. The counting argument is unconditional for every coloring and every seed satisfying the hypotheses.
