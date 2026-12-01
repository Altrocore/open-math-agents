# Prime extensions with a one-step Ramsey allowance

A red–blue coloring is *prime* if it has at least four vertices and its only nonempty modules are the singletons and the whole vertex set. A module is a set to which each outside vertex sends edges of one color, which may depend on the outside vertex.

**Theorem.** Let $k\ge 3$, and let $G$ be an $n$-vertex coloring, $n\ge2$, avoiding a monochromatic $K_k$. Then $G$ embeds as an induced subcoloring of a prime coloring avoiding a monochromatic $K_{k+1}$, on at most $n+k+2$ vertices. If $n\ge k-1$, the extension can have exactly $n+k+2$ vertices.

The extension keeps every edge of $G$. A monochromatic clique meeting $V(G)$ uses at most one new vertex.

## Splitting all modules with a small palette

Call two distinct vertices twins if their pair is a module. Together with equality, this relation is transitive. If $x,y$ and $y,z$ are twin pairs on three distinct vertices, their edges to any vertex outside the triple agree. Testing each twin pair against the third vertex also shows that all three edges within the triple have the same color. This proves transitivity and shows that every twin class is monochromatic. Its size is at most $k-1$.

Give the vertices within each twin class distinct labels from a palette of $k-1$ labels. Also consider the inclusion-minimal modules among modules of size at least two, allowing the whole graph. Distinct such modules do not contain one another. If two intersect, their intersection and both set differences are modules. Indeed, an outside vertex sees their intersection uniformly by applying the module property to whichever of the two it lies outside. For a difference $A\setminus B$, an outside vertex not in $A$ sees it uniformly by the property for $A$. For an outside vertex $v\in A\cap B$, choose $b\in B\setminus A$. Every vertex of $A\setminus B$ sees $v$ in the same color as it sees $b$, by the property for $B$. The color to $b$ is constant by the property for $A$.

Minimality now makes the three nonempty pieces singletons, so both intersecting minimal modules are twin pairs. Hence every larger minimal module is disjoint from all twin pairs and all other larger minimal modules. Assign two distinct labels inside each such module. The assignments are independent of one another and of the twin classes. Label the remaining vertices arbitrarily. Every module with at least two vertices contains an inclusion-minimal one and therefore contains two different labels.

Let $m$ be the number of labels used. Then $2\le m\le\min(n,k-1)$. Splitting a label class preserves the module-splitting property, so when $n\ge k-1$ we may take $m=k-1$. The construction below also works for each intermediate number of used labels after such a refinement.

## Extending the coloring

Add a red clique of $m$ markers, one per used label. Each old vertex sends red to its own marker and blue to the others. Add three vertices $a_1,a_2,b$. The two $a_i$ send red to every old vertex, and $b$ sends blue to every old vertex. Give $a_1a_2$ and $a_2b$ color blue, and give $a_1b$ color red. The edges from either $a_i$ to the markers are blue, and the edges from $b$ to the markers are red.

A red clique meeting the old graph uses at most one marker, since each old vertex sees only its own marker in red. It uses at most one of $a_1,a_2$ and cannot use $b$. The edges from the $a_i$ to the markers prevent it from using both types of new vertex. A blue clique meeting the old graph uses at most one marker, since all marker pairs are red. It cannot use either $a_i$, and the red edges from $b$ to the markers prevent it from using both $b$ and a marker. Among the new vertices alone the red cap is at most $m+1\le k$ and the blue cap is at most three. This proves the claimed clique allowance.

To check primality, let $A$ be a module.

- If $A$ lies wholly in the old graph and has at least two vertices, it is an old module. The marker of a label used on some but fewer than all of its vertices distinguishes it.
- If $A$ lies wholly among the new vertices, then all its vertices have the same color pattern to the old graph. Marker patterns are distinct and nonconstant because all labels are used and $m\ge2$. The only pair of new vertices with equal patterns is $a_1,a_2$, and $b$ distinguishes them.
- Suppose $A$ contains both an old vertex and a new vertex. If the new vertex is a marker, then $a_1$ must be in $A$, because an outside $a_1$ would see the marker in blue and the old vertex in red. In any case $A$ contains at least one of $a_1,a_2,b$. The blue edge $a_1a_2$ forces either $a_i$ that is in $A$ to bring in the other. The red edge $a_1b$ forces $b$ in once $a_1$ is in, and the blue edge $a_2b$ forces $a_2$ in once $b$ is in. Thus all three are in $A$. Every outside old vertex would see both red to $a_1$ and blue to $b$, so all old vertices are in $A$. Every outside marker has both colors to the old graph, so all markers are in $A$ too.

The only mixed module is the whole graph, which completes the proof.

## Consequences at true Ramsey order

The finite replay checks 4,166 extensions over every labeled seed of orders two through five. It independently tests primeness by closing pairs under distinguishing vertices, verifies the original edges and both clique caps, and checks the mixed clique condition at each old vertex. [Finite prime-extension verifier](verify_prime_extension.py)

Write $M_k=R(k,k)-1$, and let $P_k$ be the maximum order of a prime coloring avoiding a monochromatic $K_k$. Applying the theorem to an extremizer and refining the palette to $k-1$ labels gives
$$
             P_{k+1}\ge M_k+k+2\qquad(k\ge3).
$$
In particular, for $k\ge4$,
$$
   M_{k-1}+k+1\le P_k\le M_k,\qquad
   0\le M_k-P_k\le M_k-M_{k-1}-(k+1).
$$
The diagonal growth rates of the prime and unrestricted sequences therefore have the same liminf and limsup, even without a prime induced subgraph theorem. For instance, $(M_{k-1})^{1/k}=(M_{k-1}^{1/(k-1)})^{(k-1)/k}$ and the roots are bounded. This one-step sandwich leaves the existence and value of the limit open. It also leaves exact prime extremizers at the original cap open. The separate deletion argument gives an additional same-index bound $M_k-P_k=O(R(\lceil k/2\rceil,k))$. [Prime induced cores at the original cap](PRIME_RAMSEY_CORES.md)

There is a same-order version if $n\ge2k+1$. Prescribe **any** set of $k+2$ vertices whose incident edges may be recolored. The other $n-k-2\ge k-1$ vertices still induce a $K_k$-avoiding coloring. Apply the exact-size extension to this retained set, using the prescribed vertices as the markers and three additional vertices. The new prime coloring has order $n$ and avoids monochromatic $K_{k+1}$. All edges with both ends outside the prescribed set retain their original colors.

The parameter tradeoff differs from Boussaïri and Ille's prime bound. They show that the minimum number of added vertices is logarithmic in the largest size of a monochromatic module, up to explicit rounding, with a separate bound when that size is one. For a $K_k$-avoiding graph their bound uses $O(\log k)$ extra vertices and therefore gives an $O(\log k)$ clique allowance by counting added vertices alone. The unary labels here can use $k+2$ vertices to force an allowance of exactly one in each clique cap. [Boussaïri and Ille, Corollary 1.5 and Proposition 5.2](https://cdm.ucalgary.ca/article/view/62101)
