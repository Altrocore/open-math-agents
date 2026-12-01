# Induced copies with large signature cells in Ramsey colorings

All logarithms are natural. For an ordered tuple of distinct vertices, the signature of an outside vertex records the colors of its edges to the tuple in order.

**Theorem.** Fix $C>0$. There are constants $c,b>0$ depending only on $C$ such that the following holds for sufficiently large $n$. Suppose a red-blue coloring on $n$ vertices has no monochromatic clique larger than $C\log n$, and let $1\le t\le T\le c\log n$ be integers. Every prescribed ordered coloring on $t$ vertices has an induced copy with each of its $2^t$ signature cells of size at least $bn\exp(-T/b)$. From this same labeled copy, every prescribed ordered extension on $s$ more vertices, with $t+s\le T$, has at least $[bn\exp(-T/b)]^s$ distinct induced injections that extend the original embedding.

The proof applies the quantitative richness lemma of Matthew Kwan, Ashwin Sah, Lisa Sauermann and Mehtaab Sawhney. Their lemma adapts the extraction argument in Kwan and Sudakov, Lemma 4. The application below sets the richness parameters using the total embedding size $T$ before choosing the first vertex. [Kwan, Sah, Sauermann and Sawhney, *Anticoncentration in Ramsey graphs and a proof of the Erdős–McKay conjecture*, Definition 4.3 and Lemma 4.4](https://doi.org/10.1017/fmp.2023.17) · [Kwan and Sudakov, Lemma 4](https://people.math.ethz.ch/~sudakovb/ramsey-graphs-different-sizes.pdf#page=8)

## Parameters and the rich set

Use red for adjacency. Apply the richness lemma with exceptional exponent $1/4$ and the Ramsey constant for the stated clique cap, adjusting for the logarithm base. Let $\rho\in(0,1)$ be the constant it supplies. Set
$$
\varepsilon=\rho/2,\qquad
L=\max\left\{\log(1/\rho),\frac{\log(1/\varepsilon)}{\rho}\right\},
\qquad A=L+\log(1/\varepsilon).
$$
We may take
$$
c=\min\left\{\frac1{4A},\frac1{8\log 2}\right\},
\qquad b=\min\left\{\frac12,\frac1A\right\}.
$$
For the chosen $T$, let $m=n\exp(-LT)$ and $\delta=(m/n)^\rho$. Since $T\ge1$ and $LT\le AT\le(\log n)/4$, we have $n^{3/4}\le m\le\rho n$, within the lemma's range $\sqrt n\le m\le\rho n$. Also $\delta\le\varepsilon^T$.

The lemma gives an induced subgraph on a vertex set $U$ with $|U|\ge m$. For every $W\subseteq U$ with $|W|\ge\delta|U|$, at most $|U|^{1/4}$ vertices $v\in U$ have either at most $\rho|W|$ red neighbors in $W$ or at most $\rho|W|$ members of $W$ outside the red neighborhood of $v$. The latter count can include $v$ itself. Outside the exceptional set, if $|W|\ge2/\rho$, then both true color degrees into $W$ are at least $\varepsilon|W|$, allowing for the possible self-count.

## Embedding and extending the core

During the embedding, maintain that every signature cell inside $U$ has size at least $\varepsilon^i|U|$ after the first $i$ vertices have been chosen. This holds for $i=0$. For $i<T$, it ensures that each cell has size at least $\delta|U|$ and at least
$$
\varepsilon^T m=n\exp(-AT)\ge n^{3/4}.
$$
The union of the exceptional sets for all current cells has size at most $2^i n^{1/4}\le n^{3/8}$ by the definition of $c$. The prescribed edges from the next vertex to the partial copy specify one cell. That cell contains at least
$$
n\exp(-AT)-n^{3/8}\ge\tfrac12 n\exp(-AT)\ge bn\exp(-T/b)
$$
choices outside the union, uniformly for large $n$. Any such choice splits every cell into two cells of size at least $\varepsilon$ times its prior size. The true color degrees exclude the chosen vertex, so these are cells outside the enlarged copy.

Choose the first $t$ vertices using this rule and stop. The invariant already gives the stated size bound for each signature cell. For any extension of the prescribed pattern, resume the same rule in the same $U$. Each of the next $s$ positions has at least $bn\exp(-T/b)$ choices at every partial embedding. Distinct sequences of choices give distinct induced injections. This proves the theorem, including the claim for a fixed initial labeled copy.

The finite step that splits each cell, bounds the discarded roots and selects a root from the prescribed cell is also implemented in Lean. The per-cell exception bound is an explicit hypothesis of that formalization. [Finite split and choice lemmas](RichExtension.lean)

## Copies of smaller extremizers

Write $M_j=R(j,j)-1$. The classical random lower bound gives $\log M_h\ge(\log 2)h/2-o(h)$, so any $h$-avoiding coloring of order $M_h$ satisfies the host condition with $C=4$ for sufficiently large $h$. If $M_k=o(h)$ along a sequence of pairs $(k,h)$, take $t=T=M_k$ and prescribe any particular $k$-avoiding coloring of that order. The theorem embeds it as an induced copy in **every** $h$-avoiding coloring of order $M_h$, with every signature cell containing at least
$$
M_h\exp[-O(M_k+1)]=M_h^{1-o(1)}
$$
vertices.

More generally, fix any total size $M_k\le T=o(h)$ before choosing the copy. From one fixed labeled copy of the smaller extremizer, every prescribed ordered extension on $s\le T-M_k$ additional vertices can be embedded in at least $M_h^{(1-o(1))s}$ ways. The error is uniform over the prescribed patterns and $s$. This includes any prescribed larger extremal pattern of order at most $T$ whose first $M_k$ vertices have the required colors. The hypothesis concerns the **order** of the embedded pattern, and the estimate gives no transfer between extremal orders at comparable Ramsey indices.

## One nested chain realizing both limiting rates

Let $L=\liminf_k R(k,k)^{1/k}$ and $U=\limsup_k R(k,k)^{1/k}$. One can choose an increasing sequence $k_i$ and a single coloring of the positive integers so that each prefix of length $M_{k_i}$ is a true $k_i$-extremizer, the even-indexed roots tend to $L$, and the odd-indexed roots tend to $U$. Moreover, every signature on the entire preceding prefix occurs on at least $M_{k_i}^{1-o(1)}$ exterior vertices of the current prefix.

Choose the parity subsequences recursively, going far enough at each step that $M_{k_{i-1}}/k_i\le 1/i$ and the root is within $1/i$ of the desired limit. At each selected threshold one may prescribe an arbitrary extremizer up to relabeling. Embed the preceding labeled extremizer as the core in the next one by the theorem, then label the remaining vertices with the next integers. This preserves every earlier prefix. The signature estimate at each step follows from the displayed size ratio. Every prescribed pattern on any finite set of already labeled vertices consequently occurs on arbitrarily many later vertices: extend that pattern to the entire preceding prefix and apply the estimate. In particular this coloring has the extension property of the countable random graph.

Both possible limiting rates can therefore be studied within one nested chain of actual largest colorings. The thresholds selected by the construction may be arbitrarily far apart. It gives no equality between $L$ and $U$.

At indices $h$ with $R(h,h)^{1/h}\to U$, the same construction puts near-maximal cliques behind every signature. More precisely, fix $0<\lambda<1$, put $j=\lfloor\lambda h\rfloor$, and prescribe a core of $t=o(h)$ vertices. One embedded copy has, in **each** of its signature cells, at least
$$
 \exp\!\left(\big[\lambda(1-\lambda)\log U-o(1)\big]h^2\right)
$$
distinct monochromatic $j$-cliques, counting the two colors together. Every cell has $w\ge M_h\exp[-O(t+1)]$ vertices, so $\log w\ge h\log U-o(h)$ uniformly. Put $d=R(j,j)$; then $\log d\le j\log U+o(h)$ by the definition of $U$, and $d\le w$ eventually. Every $d$-subset of the cell contains such a clique. Counting its possible supersets gives at least $\binom wj/\binom dj\ge(w/d)^j$ cliques. Taking logarithms proves the assertion. In particular the size of a largest monochromatic clique in each signature cell is $(1-o(1))h$, uniformly over the cells along this sequence.
