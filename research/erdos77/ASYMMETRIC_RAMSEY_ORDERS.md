# The actual Ramsey root can be recovered using asymmetric colorings

Let $M_k=R(k,k)-1$ and let $A_k$ be the largest order of a red–blue coloring that avoids monochromatic $K_k$ and whose only color-preserving automorphism is the identity. For all sufficiently large $k$,
$$
 M_{k-2}\le A_k\le M_k,\qquad
 1\le M_k/A_k\le C
$$
for an absolute constant $C$. In particular $A_k^{1/k}/R(k,k)^{1/k}\to1$, even if the Ramsey roots oscillate. The restricted and unrestricted problems have exactly the same subsequential limits, and an explicit limiting value for either sequence transfers to the other.

The lower bound follows from an induced extension: **every** largest $k$-avoiding coloring embeds, with all its edges intact, in an asymmetric coloring avoiding $K_{k+2}$ after the addition of $O(\sqrt k)$ vertices. The proof also applies to any $k$-avoiding coloring to which no vertex can be added at the same threshold. The constant-factor comparison then follows by applying twice the bounded consecutive-ratio theorem to complete graphs. [Conlon, Fox and Sudakov, Lemma 5.5 and the following remark](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

## Distinguishing the old vertices

Write $H$ for the given coloring. Each vertex $v$ belongs to a red $(k-1)$-clique: otherwise duplicate its row with a red edge between the twins. A new forbidden clique would have to use both twins and be red, giving exactly the excluded red clique through $v$ in $H$. Thus every old vertex has red degree at least $k-2$.

Choose a pivot in $H$, split the remaining vertices by their edge color to it, and recurse in each nonempty cell. Give each pivot its depth in this binary tree. A color-preserving automorphism preserving these depth labels fixes every pivot. It fixes the unique root, preserves each of its two child cells individually, and in each such cell fixes the unique vertex of least depth. Iterate. Along a path, all earlier pivots whose branch was chosen in red, together with the last pivot, form a red clique. The analogous blue vertices form a blue clique. Hence the depth is at most $2(k-2)$, and at most $2k-3$ labels are used.

## Encoding those labels in the edge colors

Take a red clique $T$ of $d=\lceil3\sqrt{k}\rceil$ new vertices. For large $k$, $\binom d2\ge 2k-3$. Assign a different unordered pair in $T$ to each depth. Join each old vertex in red to precisely its assigned pair and in blue to the other tags. Add a second red clique $B$ of $L=8d$ new vertices, with all its edges to the old graph blue.

Choose the red incidences between $B$ and $T$ such that the bipartite graph has trivial part-preserving automorphism group and each tag has between one and $3L/4$ red neighbors in $B$. These conditions hold with probability tending to one for independent fair incidences. Indeed the probability that any of the $d$ column degrees falls outside the specified interval tends to zero by the binomial tail bound. For permutations moving $a$ vertices of $B$ and $b$ of $T$, at least $(ad+bL)/2$ of the $Ld$ positions move. Each nontrivial position orbit has length at least two, so invariance of the bits has probability at most $2^{-(ad+bL)/4}$. There are at most $L^a d^b$ choices. Summing the product over $(a,b)\ne(0,0)$ gives $o(1)$ as both sizes grow in fixed proportion.

In the completed graph take the intrinsically defined set of vertices with red degree at most $L+d$. It contains $B$ and excludes all old vertices, since $k-2>L+d$ for sufficiently large $k$. Within this set $B$ is the unique red $L$-clique: any clique containing a tag has at most $3L/4$ beacon vertices and at most $d$ tags, with $3L/4+d<L$. Thus every automorphism preserves $B$. The tags are exactly the vertices outside $B$ with a red neighbor in $B$. The chosen incidence graph fixes both sets pointwise. The unordered tag pairs recover the depth of each old vertex, so the pivot argument fixes the whole old graph.

Finally, a red clique meeting the old graph uses at most two new vertices, both tags. A blue clique uses at most one vertex of each of the two new red cliques. A clique using only new vertices has at most $9d<k$ vertices for sufficiently large $k$. This proves the extension. It gives a reduction to asymmetric hosts at the actual exponential rate. Estimating the largest orders in that restricted class remains necessary for Erdős #77.

## Counting different asymmetric extensions of one prescribed seed

With $O(\sqrt k)$ added vertices the same proof already gives $2^n$ pairwise nonisomorphic asymmetric extensions of each prescribed saturated seed of order $n$. Indeed $\binom d2\ge 2(2k-3)$ eventually. Reserve two different tag pairs for each depth; independently choose either one for every old vertex. Each pair still identifies its depth.

For $O(k)$ added vertices the count improves to $(ck)^n$ for an absolute constant $c>0$, all at the **same order** and still avoiding $K_{k+2}$. Take $d=\lfloor k/20\rfloor$ and $L=8d$. The red-degree separation and the new-only clique bound both hold because $9d<k-2$ for large $k$. Divide the $\binom d2$ pairs among the at most $2k-3$ depth labels, reserving at least $ck$ pairs per label. Keep the chosen incidence matrix fixed in every extension. An isomorphism between two resulting graphs must identify the same two distinguished sets and act identically on them, since their incidence matrix has no nontrivial part-preserving automorphism. On the old graph it preserves the decoded depth and therefore fixes every old vertex. Hence different pair choices really do give different graphs up to isomorphism.

The exponent $\Theta(n\ln k)$ has the best possible order for a fixed new graph under this particular mixed-clique guarantee. Suppose every permitted old row has red neighbors in the new graph that avoid red triangles, and blue neighbors that avoid blue triangles. The new graph itself avoids monochromatic $K_{k+2}$. A single allowed row partitions it into two sets of size at most $R(3,k+2)-1=O(k^2)$ by the binomial Ramsey bound. For any two rows, the set of positions that are red in the first and blue in the second avoids both colors of triangle and has at most five vertices. The reverse disagreement has the same bound. Thus all allowed rows lie in a Hamming ball of radius ten about the first row, with only $k^{O(1)}$ possibilities. On a fixed labeled seed and fixed labeled new graph there can be at most $\exp(O(n\ln k))$ choices of cross edges, which also bounds the number of isomorphism classes. Both constructions above satisfy the stated row condition.
