# Which large prime symmetries can occur at an actual Ramsey maximum?

Let $M_k=R(k,k)-1$ and call a red–blue coloring valid if it has no monochromatic $K_k$. Automorphisms preserve the edge colors. For $a,b\ge1$ write $Q(a,b)=R(a+1,b+1)-1$, the maximum order with red clique cap $a$ and blue clique cap $b$.

**Theorem.** Suppose a valid coloring of order $n=M_k-\delta$ has an automorphism of prime order $p>M_{k-1}$. There are an integer $e$ with $0\le e\le\delta$ and a number
$$
 Q\in\{0\}\cup\{Q(a,b):1\le a,b\le k-1\}
$$
for which $M_k-Q-e$ is a **positive** multiple of $p$. At exact maximum no error term is needed. For every sufficiently large $k$, the number of different such prime orders across **all** valid graphs within $D$ vertices of maximum is at most
$$
 (D+1)\left(1+\binom{k}{2}\right).                         \tag{1}
$$

**Proof.** The moving orbits all have length $p$; write $m\ge1$ for their number. Each fixed vertex sees an entire orbit in one color. For two fixed vertices $x,y$, collect the orbits seen red by $x$ and blue by $y$. Their union has at most $M_{k-1}$ vertices: a red $(k-1)$-clique there extends with $x$ and a blue one extends with $y$. As $p>M_{k-1}$ the directed disagreement is empty. Exchanging $x,y$ shows that every fixed vertex has exactly the same colors to all moving vertices. [Lean proof for the orbit disagreement and signature equality](OrbitSignature.lean)

If the fixed set is empty, take $Q=0$, $e=\delta$. Otherwise let $f$ be its size and $a,b$ its actual red and blue clique caps. Every outside vertex sees the whole fixed set uniformly. Replace it by any coloring of order $Q(a,b)$ with the same upper caps and copy its exterior edges. A monochromatic clique meeting both sides uses at most as many replacement vertices as it could have used in the old fixed set, since the relevant cap was attained there. Hence $f\le Q(a,b)\le f+\delta$ by maximality of $M_k$. Now
$$
 M_k-Q(a,b)=mp+e,\qquad e=\delta+f-Q(a,b)\in[0,\delta].
$$
This is where knowledge of the true maximum enters. By the bounded consecutive Ramsey ratio and $M_{k-1}\to\infty$, eventually $M_k<M_{k-1}^2$. Each positive integer tested in (1) therefore has at most one prime divisor above $M_{k-1}$. Symmetry of $Q(a,b)$ gives at most $\binom{k}{2}$ choices from positive caps. [Conlon, Fox and Sudakov, Lemma 5.5 and the following remark](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

For fixed $1<b<\sqrt2$ there is a set of indices of positive lower density with $M_k\ge b M_{k-1}$. Indeed $M_k/M_{k-1}\le C$ for some constant $C>b$. Summing logarithms and using Spencer's lower bound gives lower density at least $(\ln\sqrt2-\ln b)/(\ln C-\ln b)$. At these indices the interval $(M_{k-1},M_k]$ contains $\Omega_b(M_k/\ln M_k)$ primes by the prime number theorem. Even for $D=\lfloor M_k/k^4\rfloor$, (1) excludes all but a vanishing fraction of them simultaneously for all those near-maximum graphs. This estimates the symmetry types of actual maximum-order colorings. The size $M_k$ itself still has to be bounded to settle its exponential growth rate. [Spencer’s lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

## Fixed vertices when the orbits are smaller

Write $a(v)$ for the number of moving orbits that a fixed vertex $v$ sees in red. For $s<k$ and $\ell p\ge R(s,k)$,
$$
 \sum_{v\text{ fixed}}\binom{a(v)}{\ell}\binom{m-a(v)}{\ell}
 \le \binom m\ell\binom{m-\ell}{\ell}M_{k-s}
 \qquad (2\ell\le m).
$$
Choose disjoint ordered bundles of $\ell$ orbits each. The first union has a red $K_s$, and the second has a blue $K_s$. The fixed vertices seeing the first bundle in red and the second in blue consequently induce a $(k-s)$-avoider. Double-count the fixed vertices and the bundle choices. For $\ell=1$ this bounds the number of nonconstant signatures, counted with multiplicity, by $mM_{k-s}$ when $m\ge2$, since $a(m-a)\ge m-1$ for them. If $mp\ge R(k-1,k)$, the moving part contains a top clique of each color and every fixed vertex has a nonconstant signature.

## The sharp order with a 17-fold rotation at threshold five

**The maximum is 36.** There are exactly **16** color-preserving isomorphism classes at that order, or **8** if the two colors may be exchanged.

A valid coloring has at most 45 vertices, so a permutation of order 17 has one or two moving orbits. Each orbit contains a triangle of each color, since $R(3,5)=14$. With one orbit, the fixed vertices seeing the orbit red form a blue clique, and the fixed vertices seeing it blue form a red clique. This gives at most eight fixed vertices. With two orbits, the 34 moving vertices contain a four-clique of each color by $R(4,5)=25$. A fixed vertex must therefore see the two orbits in different colors. No two fixed vertices can have the same such signature: either color on their connecting edge completes a five-clique with a matching triangle in one orbit. This proves the upper bound. At equality there is one fixed vertex of each mixed type. Consequently neither orbit can contain a four-clique of either color. [Angeltveit and McKay on $R(5,5)$](https://doi.org/10.1002/jgt.70029) · [McKay’s smaller Ramsey catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

Index both orbits by the simultaneous shift on $\mathbb Z/17$. Each has eight undirected displacement bits. Exhaustion of the 256 internal signings leaves exactly the quadratic residues or their complement for each orbit. Normalize the first to the Paley convention by choice of generator. The cross edges have 17 displacement bits. Of the 131,072 possible cross rows, exactly 1,666 have an admissible second-layer signing; each has precisely one. In 34 rows the second layer uses the same Paley convention and in the other 1,632 it uses the complement. Each of these hosts admits both mixed fixed vertices, with **either** color between them. A clique using one fixed vertex would need a matching four-clique in a single orbit. A clique using both has no matching moving vertex. This gives attainment as well as the input family for classification.

For completeness up to ordinary graph isomorphism, an order-17 subgroup in a 36-vertex witness is Sylow. A Sylow 17-subgroup of the symmetric group at this degree has order $17^2$, generated by independent rotations of two disjoint 17-sets. If a subgroup of this order contained the prescribed simultaneous rotation, it would have the same two moving orbits and contain a rotation of just one. This would make the cross color constant, contrary to validity since each orbit contains triangles in both colors. Sylow conjugacy thus allows any isomorphism to be adjusted to normalize the prescribed rotation subgroup. The normalizer uses a common nonzero multiplier, independent translations, optional interchange of the cycles and a permutation of the fixed points determined by their signatures. The offline verifier factors the 3,332 normalized choices (including the fixed edge) by precisely these relabelings. It rechecks each explicit relabeling on the entire adjacency matrix. [Verifier and representatives](verify_cyclic_seed_extension.py)

A further independent check of single-cycle cases exhausts all $2^{21}$ undirected circulant signings on 43 vertices. None avoid both five-cliques. Exactly 20 of the $2^{20}$ order-41 signings succeed. In particular the method recovers the exclusion of prime orders at least 17 for every valid graph of orders 42 through 45: for $p=19$ two moving orbits allow at most two fixed points by the same argument, and one orbit allows at most eight; for $p=23$ only one orbit fits. For larger primes a single orbit already has a four-clique of both colors and admits no fixed points, leaving only the cyclic order-43 check. Prior work gives stronger exclusions for the prime divisors of automorphism groups in that range. The sharp order-36 classification above addresses its own symmetry class. [Prior orbit exclusions](https://rstation.ai/problems/ramsey_5_5/papers/4/v1) · [Earlier independent certificates](https://github.com/techno-optimist/r55-rigidity-certificates/blob/main/PAPER.md)

Replay from the repository root with `python3 -I research/erdos77/verify_cyclic_seed_extension.py --check-direct`. The direct mode also checks forbidden cliques on all 1,105 representative two-layer pairs surviving the necessary edge constraints.
