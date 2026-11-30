# One-vertex extensions of Ma’s 1,660-vertex coloring

Yue Ma published a coloring of 1,660 vertices proving $R(12,12)\ge1661$. Fix **every edge of that particular coloring** and consider adding one vertex $x$. Its 85 edges to Ma’s core may be chosen arbitrarily. Call the other 1,575 vertices the bulk. A bulk row records the colors from $x$ to them. [Ma’s paper](https://hexagonmath.org/2611.00248v2) · [Pinned graph and upstream checks](https://github.com/YueMa0/r1212-1661/tree/2016a04887aa10069207c935326aba8df7636f8d)

Every extension avoiding a monochromatic $K_{12}$ satisfies all of the following.

| Reference bulk row | Necessary difference |
| --- | --- |
| A copy of any of the 1,575 surviving Mathon vertices $h$ | At least 104 changes **away from $h$**, whichever color is chosen on $xh$ |
| A copy of any of the 21 removed Mathon labels | At least 57 changes |
| An all-red or all-blue bulk row | At least 141 changes |

In particular all 1,596 literal Mathon copy types fail. The two constant types also fail. These conclusions concern one fixed graph. The existence of a more distant new row and the Ramsey bound $R(12,12)\ge1662$ both remain open here.

## Forcing with two constant families

The bulk $V$ is the Mathon coloring $M(797)$ on 1,596 vertices with a set $D$ of 21 labels removed. In Ma’s graph eleven core vertices see the whole bulk in red and form a blue clique. Eleven others see the bulk in blue and form a red clique. The checker reads both families directly from the adjacency matrix.

If the red neighbors of $x$ in $V$ contain a red $K_{10}$, then a red edge from $x$ to any of the eleven constant-red vertices completes a red $K_{12}$. Giving all eleven edges the color blue instead completes a blue $K_{12}$. Both colors therefore obey the same necessary condition. The proposed row must extend the bulk to an $(11,11)$-avoiding coloring.

## A counting bound for every surviving center

The finite-field labels of $M(797)$ form two copies of $\mathbb F_{797}$, called layers. There are also two infinity labels, both removed from the bulk. For distinct field coordinates the edge is red if the difference is a nonzero square and the layers agree, or if it is a nonsquare and the layers differ. A common translation, multiplication by any nonzero square, and simultaneous layer swap preserve all colors among finite labels. Two vertices in different layers at the same coordinate are antipodes.

For each color the certificate gives a $K_{10}$ with ten distinct finite coordinates. Within this seed, the number of *other* vertices in the same layer as its root ranges on both sides of $9/2$. For the red seed the two counts are 1 and 7, and for the blue seed they are 0 and 8. Randomly choose between these root types with probabilities that make the mean $9/2$. Fix a bulk center $h$. Translate a uniformly random nonzero square dilation of the seed so that the chosen root has the coordinate of $h$, swapping layers if needed to take the root to $h$.

This gives a monochromatic $K_{10}$ through $h$. Its nine other vertices form a random set $P$. In each layer the eligible coordinates belong to a single quadratic character class relative to $h$, of size 398. Square dilations are transitive on that class. Hence each eligible vertex in each layer belongs to $P$ with probability exactly $(9/2)/398=9/796$. All other vertices have probability zero. Every set that meets *all* these $P$ must therefore contain at least $\lceil796/9\rceil=89$ eligible vertices, by the union bound.

Take the seed color to be the color of $xh$. If $P$ misses the removed labels and the bulk incidences changed from the row of $h$, the ten vertices $P\cup\{h\}$ contradict the forcing condition above. For every surviving $h$, at most 16 removed eligible vertices have the chosen color to $h$. The checker counts them from the 21 recorded labels, for both colors. At least $89-16=73$ further eligible bulk vertices must change. In fact these 73 edges must all change **away from the color of $xh$**.

For a constant row, uniformly translate the seed and uniformly swap its layer, without fixing a root. Each finite label has inclusion probability $10/1594$. If $x$ has no matched $K_{10}$ of this color, the bulk edges in the other color and the 19 removed finite labels meet every translated seed. There must be at least $\lceil1594/10\rceil-19=141$ such bulk edges. Apply this to both colors.

## Core clauses for the 21 removed labels

For a prescribed bulk row, an old monochromatic $K_{11}$ whose bulk vertices all have matching proposed edges imposes a clause. At least one proposed edge to its core vertices must have the opposite color. An empty clause already forbids the row. The small certificate consists of 323 explicit old $K_{11}$ witnesses across the 21 removed-label and two constant rows. For each row their clauses on the 85 core variables are jointly unsatisfiable. The exact checks use only 19 to 111 bulk coordinates per row. Consequently that row is excluded even if every bulk edge outside its checked coordinates is chosen anew. [Exact witnesses](certificates/ma1660_fixed_rows.json)

A stronger certificate allows 25 arbitrary bulk changes. For each clause it gives 26 old monochromatic $K_{11}$ completions with the same core and pairwise disjoint bulk parts. Any 25 changes leave one completion intact. Each clause remains necessary and the core clauses are still jointly unsatisfiable. A separate Python checker verifies every edge, bulk incidence and disjointness condition, then uses elementary Boolean branching and unit propagation to establish unsatisfiability. Its verdict is independent of the solver used to discover the clauses. [Robust witnesses](certificates/ma1660_robust_rows.json) · [Checker](verify_ma_extension.py)

## Changes forced in the other direction

Take a proposed change on $xv$ from the reference color of $gv$ to its opposite $b$. Every blue or red $K_9$ of color $b$ in the common $b$-neighborhood of $g,v$ must contain a removed label or an incidence changed **from** $b$. Otherwise those nine vertices and $v$ give a $b$-colored bulk $K_{10}$ seen entirely in $b$ by $x$. Thus each disjoint surviving $K_9$ forces a separate change in the other direction.

For a finite center $g$ and a finite $v$ at a different coordinate, translations, square dilations and layer swap reduce the ordered pair to four cases. Use $A_0$ as center and $A_1,A_2,B_1,B_2$ respectively as the other point. Here $1$ represents squares and $2$ nonsquares. Their common opposite-color neighborhoods contain respective packings of 34, 36, 34, and 34 disjoint finite $K_9$'s. For a surviving center $h$, at least 89 removed or changed finite edges of the color $c$ of $xh$ were needed to hit the rooted $K_{10}$ family. At least one of those edges really changed at a non-antipodal neighbor $v$. Hence at least 34 removed or changed edges of the *other* color are needed by the packing for $(h,v)$. The two counts have disjoint colors, and only 19 finite labels are missing. This proves the stronger bound of $89+34-19=104$ changes outside $h$.

For each removed label $g$ the checker tries multiple packings per canonical pair and counts which survive the 19 finite deletions. There are two extra canonical cases for an infinity center, with test vertex $A_0$ or $B_0$. For each color $b$, let $d_g(b)$ be the minimum of the largest surviving packing over non-antipodal changes into color $b$. For the 21 labels the certificate gives $d_g(b)\ge25$ and $d_g(0)+d_g(1)\ge57$. The radius-25 certificate guarantees that some non-antipodal edge changes. Its opposite-direction requirement includes a non-antipodal change because at most one bulk vertex is the antipode. Applying the bound in both directions proves the asserted 57. The six canonical graphs, their packings, every transported deletion set, and the core clauses can all be checked in one standard-library run. [Packing witnesses](certificates/ma1660_flip_templates.json) · [Checker](verify_ma_extension.py)

The generic implication from the robust core clauses to a forbidden clique also has a Lean kernel proof. Its hypotheses are the old monochromatic cliques, pairwise disjointness of completions and coverage of all assignments of core edges. The Python replay establishes those hypotheses for the concrete matrix. [Lean proof](ExtensionCertificate.lean)

An unrestricted candidate with 830 edges of each color passes every individual old-clique test from the exact and radius-25 certificates. The checker exhibits two additional old cliques which give a red and a blue $K_{12}$ through the proposed vertex. A search for a new graph needs a way to find such previously unseen cliques. [Rejected candidate and its two witnesses](certificates/ma1660_rejected_row.json)

## Reproduce

Run from this directory with Python 3. The checker verifies the source SHA-256 and reconstructs the bulk matrix from the Mathon formula before reporting the bounds.

```sh
curl --fail --location --output /tmp/ma-r1212-1660.graph \
  https://raw.githubusercontent.com/YueMa0/r1212-1661/2016a04887aa10069207c935326aba8df7636f8d/graph/r1212_1660.graph
python3 verify_ma_extension.py /tmp/ma-r1212-1660.graph
```
