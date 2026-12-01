# The actual Ramsey root can be recovered using asymmetric colorings

Let $M_k=R(k,k)-1$ and let $A_k$ be the largest order of a red–blue coloring that avoids monochromatic $K_k$ and whose only color-preserving automorphism is the identity. For all sufficiently large $k$,
$$
 M_{k-2}\le A_k\le M_k,\qquad
 1\le M_k/A_k\le C
$$
for an absolute constant $C$. In particular $A_k^{1/k}/R(k,k)^{1/k}\to1$, even if the Ramsey roots oscillate. The restricted and unrestricted problems have exactly the same subsequential limits, and an explicit limiting value for either sequence transfers to the other.

A sharper construction gives $O(k^{1/5})$ added vertices at the same allowance, and a matching exponent under a per-vertex constraint on the new edges. [Sharp extension cost](SPLIT_PARTITION_GROWTH.md)

The elementary lower bound follows from an induced extension: **every** largest $k$-avoiding coloring embeds, with all its edges intact, in an explicitly constructed asymmetric coloring avoiding $K_{k+2}$ after the addition of $O(\sqrt k)$ vertices. The proof also applies to any $k$-avoiding coloring to which no vertex can be added at the same threshold. The constant-factor comparison then follows by applying twice the bounded consecutive-ratio theorem to complete graphs. [Conlon, Fox and Sudakov, Lemma 5.5 and the following remark](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

## Distinguishing the old vertices

Write $H$ for the given coloring. Each vertex $v$ belongs to a red $(k-1)$-clique: otherwise duplicate its row with a red edge between the twins. A new forbidden clique would have to use both twins and be red, giving exactly the excluded red clique through $v$ in $H$. Thus every old vertex has red degree at least $k-2$.

Choose a pivot in $H$, split the remaining vertices by their edge color to it, and recurse in each nonempty cell. Give each pivot its depth in this binary tree. A color-preserving automorphism preserving these depth labels fixes every pivot. It fixes the unique root, preserves each of its two child cells individually, and in each such cell fixes the unique vertex of least depth. Iterate. Along a path, all earlier pivots whose branch was chosen in red, together with the last pivot, form a red clique. The analogous blue vertices form a blue clique. Hence the depth is at most $2(k-2)$, and at most $2k-3$ labels are used.

## Encoding those labels in the edge colors

Take a red clique $T$ of $d=\lceil3\sqrt{k}\rceil$ new vertices. For large $k$, $\binom d2\ge 2k-3$. Assign a different unordered pair in $T$ to each depth. Join each old vertex in red to precisely its assigned pair and in blue to the other tags. Add a second red clique $B$ of $L=d+5$ new vertices, with all its edges to the old graph blue.

To define the incidences between the two new sets, put an auxiliary tree on the $d$ tag labels. Give its central vertex three paths of lengths $1,2,d-4$. For $d\ge7$ the three lengths differ, so the only automorphism of the tree fixes its center and every vertex of each path. Use as red neighborhoods of beacon vertices the $d-1$ endpoint pairs of the tree edges and six distinct singleton tag sets. Each tag sees between one and four red beacons. Any part-preserving automorphism of this bipartite incidence graph preserves the pairs, hence induces a tree automorphism on the tags. After it fixes every tag, the distinct neighborhoods fix all beacons.

In the completed graph take the intrinsically defined set of vertices with red degree at most $L+1$. It contains $B$ and excludes all old vertices, since $k-2>L+1$ for sufficiently large $k$. Within this set $B$ is the unique red $L$-clique: any clique containing a tag has at most four beacon vertices and at most $d$ tags, with $4+d<L$. Thus every automorphism preserves $B$. The tags are exactly the vertices outside $B$ with a red neighbor in $B$. The chosen incidence graph fixes both sets pointwise. The unordered tag pairs recover the depth of each old vertex, so the pivot argument fixes the whole old graph.

Finally, a red clique meeting the old graph uses at most two new vertices, both tags. A blue clique uses at most one vertex of each of the two new red cliques. A clique using only new vertices has at most $2d+5<k$ vertices for sufficiently large $k$. This proves the extension. It gives a reduction to asymmetric hosts at the actual exponential rate. Estimating the largest orders in that restricted class remains necessary for Erdős #77.

## Counting different asymmetric extensions of one prescribed seed

With $O(\sqrt k)$ added vertices the same proof already gives $2^n$ pairwise nonisomorphic asymmetric extensions of each prescribed saturated seed of order $n$. Indeed $\binom d2\ge 2(2k-3)$ eventually. Reserve two different tag pairs for each depth; independently choose either one for every old vertex. Each pair still identifies its depth.

For $O(k)$ added vertices the count improves to $(ck)^n$ for an absolute constant $c>0$, all at the **same order** and still avoiding $K_{k+2}$. Take $d=\lfloor k/20\rfloor$ and $L=d+5$. The red-degree separation and the new-only clique bound both hold because $2d+5<k-2$ for large $k$. Divide the $\binom d2$ pairs among the at most $2k-3$ depth labels, reserving at least $ck$ pairs per label. Keep the chosen incidence matrix fixed in every extension. An isomorphism between two resulting graphs must identify the same two distinguished sets and act identically on them, since their incidence matrix has no nontrivial part-preserving automorphism. On the old graph it preserves the decoded depth and therefore fixes every old vertex. Hence different pair choices really do give different graphs up to isomorphism.

The exponent $\Theta(n\ln k)$ has the best possible order for a fixed new graph under this particular mixed-clique guarantee. Suppose every permitted old row has red neighbors in the new graph that avoid red triangles, and blue neighbors that avoid blue triangles. The new graph itself avoids monochromatic $K_{k+2}$. A single allowed row partitions it into two sets of size at most $R(3,k+2)-1=O(k^2)$ by the binomial Ramsey bound. For any two rows, the set of positions that are red in the first and blue in the second avoids both colors of triangle and has at most five vertices. The reverse disagreement has the same bound. Thus all allowed rows lie in a Hamming ball of radius ten about the first row, with only $k^{O(1)}$ possibilities. On a fixed labeled seed and fixed labeled new graph there can be at most $\exp(O(n\ln k))$ choices of cross edges, which also bounds the number of isomorphism classes. Both constructions above satisfy the stated row condition.

## Prescribing the full automorphism group

The same root reduction holds for **every fixed finite group** $\Gamma$. Let $A_k(\Gamma)$ maximize the valid order over graphs whose full color-preserving automorphism group is isomorphic to $\Gamma$. Then $M_{k-2}\le A_k(\Gamma)\le M_k$ for all sufficiently large $k$ (the threshold may depend on $\Gamma$). The group in this construction fixes the original extremizer pointwise.

Choose a finite simple graph $J$ with automorphism group $\Gamma$, which exists by Frucht’s theorem. In the tag construction take the disjoint union of the asymmetric tree and $J$ as the auxiliary graph, with all its vertices still forming one red clique in the Ramsey coloring. The old labels use only pairs of tree tags. Use one beacon per auxiliary edge and one per singleton tag. For large $k$ the tree is the unique auxiliary component of its order, since it has more vertices than $J$. [Frucht, *Graphs of Degree Three with a Given Abstract Group*](https://doi.org/10.4153/CJM-1949-033-6)

If $J$ has $h$ vertices, $e$ edges and maximum degree $\Delta$, there are $d+h$ tags and $L=2d+h+e-1$ beacons. Each tag has at most $\max(4,\Delta+1)$ red beacon neighbors. For fixed $J$ and large $k$,
$$
 d+h+\max(4,\Delta+1)<L,\qquad L+1<k-2,\qquad L+d+h<k.
$$
These are exactly the recognition, degree and new-clique bounds used above. On the recovered tag set the two-element red beacon neighborhoods reconstruct the auxiliary graph. Hence any automorphism fixes the tree pointwise and acts on $J$ by an automorphism. It fixes the old vertices by their depth labels. Conversely every automorphism of $J$ acts on its edge and singleton beacons, giving a unique automorphism of the whole coloring. This proves the assertion about the **full** group.

For example one may even prescribe $S_{\lfloor k/4\rfloor}$, acting on a growing set of added vertices: use that many isolated tags as $J$. They form singleton components, disjoint from the large asymmetric tree. The same three displayed bounds still hold with $d=\lceil3\sqrt k\rceil$, $e=\Delta=0$. Thus these graphs with growing symmetry groups also recover the unrestricted Ramsey roots. Large prime orders comparable with the extremal graph order face much more stringent conditions. [Prime-order symmetry at the true maximum](PRIME_ORDER_SYMMETRY.md)

## Finite checks

At clique threshold four, the unrestricted maximum is 17 and the asymmetric maximum is exactly 15. The complete catalogue has one graph of order 17 and two of order 16, all with nontrivial automorphisms. Of the 640 graphs on 15 vertices, 508 are asymmetric. At threshold five the first graph in McKay’s 42-vertex file is asymmetric, so $42\le A_5\le M_5\le45$. [McKay’s catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Upper bound on $R(5,5)$](https://doi.org/10.1002/jgt.70029)

The depth-label rigidity and the uniqueness of a preserving isomorphism have Lean proofs. A separate offline replay constructs the incidence graph and two differently encoded extensions of a 3,969-vertex seed at threshold 64. It checks the parts, the clique caps used in the construction and the distinguishing certificates. Run `python3 -B research/erdos77/verify_rigid_extension.py` from the repository root. [Lean lemmas](RigidDepth.lean) · [Construction and catalogue replay](verify_rigid_extension.py)
