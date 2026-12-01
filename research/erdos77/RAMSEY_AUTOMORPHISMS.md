# Automorphisms of exponential-order Ramsey colorings

Fix $a>0$. If a red–blue coloring $G$ on $n\ge e^{ak}$ vertices avoids a monochromatic $K_k$, then
$$
                     |\operatorname{Aut}(G)|\le \exp(C_a n)
$$
for a constant $C_a$ depending only on $a$. Automorphisms here preserve the two colors. In particular the bound holds for every coloring at the largest order $M_k=R(k,k)-1$, by the classical exponential lower bound. In the range where $n$ exceeds $R(\lceil k/2\rceil,k)$ by an exponential factor, the proof gives a sublinear determining set and $\log|\operatorname{Aut}(G)|=o(n)$.

The proof uses traces on a small set of vertices and groups of vertices with similar neighborhoods. Shelah used these ideas in proving that a Ramsey graph has exponentially many nonisomorphic induced subgraphs. We give the finite disagreement and group counts needed for the automorphism and restriction estimates here. [Shelah, *Erdős and Rényi conjecture*](https://arxiv.org/abs/math/9707226) · [Application to restrictions from largest colorings](RESTRICTION_SUPPORT.md)

## A finite bound on groups with similar rows

Represent the coloring by its symmetric red adjacency matrix $c$, with zeros on the diagonal. Row distance counts the columns at which two rows differ. Take integers $2\le l<k$, $S=R(l,l)$, and $Q=R(\lceil k/l\rceil,k)$. Suppose there are $g$ disjoint groups of size $S$, each with a representative whose row is at distance at most $T$ from every row in its group. Then
$$
                         g\le 2(Q-1)(1+2ST).                       \tag{1}
$$

Join two groups in an auxiliary graph if the cut between them uses both colors. For a conflicting pair with representatives $u,v$, choose cross endpoints $x,y$ with $c(x,y)\ne c(u,v)$. At least one of $c(x,y)\ne c(u,y)$ and $c(y,u)\ne c(v,u)$ holds by symmetry. Charge the pair to that row disagreement. A charge identifies both groups through the row vertex and the column vertex. Hence distinct unordered pairs receive distinct charges. There are at most $gST$ charges and the auxiliary graph has average degree at most $2ST$. It has an independent set of at least $g/(1+2ST)$ groups, by the random-order independent-set bound (retain vertices earlier than all their neighbors and apply Jensen's inequality).

All joins between those groups are monochromatic. Every group contains an $l$-clique in one of the two colors. Among groups assigned red, a red clique of $\lceil k/l\rceil$ groups would yield a red $K_k$ by taking their internal red cliques. A blue clique of $k$ groups would yield a blue $K_k$ by taking one vertex per group. Hence at most $Q-1$ groups can be assigned red. The same argument applies to blue. This proves (1). The row charge and its finite cardinality inequality have Lean proofs. Apply them on the union of the groups. [Lean lemmas](RamseyBlockConflicts.lean)

## Anchors and permutations

For $n\ge 2$ and $1\le T\le n$, there is a set of at most $b=\lceil3n\ln(n)/T\rceil$ anchors on which every two rows at distance greater than $T$ differ. Sample $b$ columns independently with replacement. A given pair at distance greater than $T$ agrees on every sample with probability at most $\exp(-bT/n)\le n^{-3}$. The union bound over all pairs is strictly below one.

Partition the vertices outside the anchors by their row signatures on the anchors. Rows in one cell are at distance at most $T$. Split each cell of size at least $S$ into disjoint groups of size $S$ with a remainder smaller than $S$. Such a cell contains fewer than twice as many vertices as its groups cover. If $h$ is the total number of vertices in these large cells, (1) gives
$$
                        h\le4S(Q-1)(1+2ST).
$$
An automorphism has at most $n^b$ choices for the ordered images of the anchors. Their pointwise stabilizer permutes the vertices within each cell. Bounding the permutations on the $h$ exceptional vertices by $n^h$, and those on smaller cells by $(S-1)^n$, gives
$$
              \ln|\operatorname{Aut}(G)|\le n\ln(S-1)+(b+h)\ln n.  \tag{2}
$$

For fixed $l$, the binomial Ramsey upper bound gives
$$
 \ln Q\le [f(1/l)+o(1)]k,\qquad
 f(x)=(1+x)\ln(1+x)-x\ln x.
$$
Choose $l$ sufficiently large that $f(1/l)<a/2$. Then $S$ is fixed and $Q\le n^{1/2}$ for all sufficiently large $k$. Set $T=\lceil n^{1/4}\rceil$. Both $b$ and $h$ are $O_a(n^{3/4}\ln n)$, so the second term of (2) is $o(n)$. Enlarging $C_a$ covers the remaining finite orders. This replaces the earlier $(2k-3)^n$ bound at exponential orders. [Earlier estimate for arbitrary orders](EXTREMIZER_SYMMETRY.md)

For $l=2$ we have $S=2$. Every small cell is a singleton, so the anchors together with the exceptional vertices are a determining set. If $Q=R(\lceil k/2\rceil,k)\le n^{1-\eta}$ for fixed $0<\eta<1$, taking $T=\lceil n^{\eta/2}\rceil$ gives a determining set of size $O(n^{1-\eta/2}\ln n)$ and $\ln|\operatorname{Aut}(G)|=o(n)$. The binomial estimate suffices for this conclusion when $\liminf n^{1/k}>3\sqrt3/2$. A stronger off-diagonal estimate gives the same conclusion above $2.406821$. [Off-diagonal estimate and numerical replay](PRIME_RAMSEY_CORES.md)

The exponential order in the first theorem matters. Start from a $q$-vertex coloring with both clique numbers at most $\lceil3\log_2 q\rceil$, available by the first moment for all large $q$. Replace each vertex by a red clique of size $t$ and inherit all colors between blocks. This gives $n=tq$ vertices, both clique numbers at most $t\lceil3\log_2 q\rceil$, and at least $(t!)^q$ automorphisms. For fixed $t=2$ this already gives $\exp(\Omega(n))$ automorphisms at exponential order. Letting $t$ grow rules out a universal constant $C$ in $\exp(Cn)$ without any growth hypothesis.

## The cost of completing even one new vertex

Let $H$ be any fixed $k$-avoider on $n\ge e^{ak}$ vertices. Put $N=M_k$, assume $n<N$, and let $m=N-n$. Let $U_k$ count the color-preserving isomorphism classes at the maximum order. Complete $H$ by assigning independent fair colors to all $mn+\binom m2$ fresh edges. For some $c_a>0$, uniformly in $H$ and $m\ge1$ at all large $k$,
$$
            \Pr(\text{the completion avoids }K_k\text{ in both colors})
                \le \min\{1,U_k\exp(-c_a m n)\}.                 \tag{3}
$$
In particular this applies at $n=M_k-1$, where $m=1$. If there are $\exp(o(M_k))$ largest isomorphism classes, every host one vertex short of the maximum has an exponentially small fraction of successful stars. Conversely, even one such host with success probability $\exp(-o(M_k))$ forces $\exp(\Omega(M_k))$ largest isomorphism classes.

Use the anchor set above for $H$. The pointwise stabilizer preserves each signature cell. Let $c$ be the number of nonempty cells outside the anchors, so $c\ge(n-b-h)/(S-1)$. The cross edges to the $m$ new labeled vertices give an $m$-bit word at every old vertex. In each cell and each new column, the parity of the bits in the cell is invariant under the stabilizer. These $mc$ parity restrictions are independent because their nonempty coordinate sets are disjoint. Its orbit on any fixed array therefore has at most $2^{mn-mc}$ elements. The full automorphism group has at most $n^b$ cosets of the stabilizer. The Lean proof recovers one row in each nonempty cell from its parities and all the other rows, then bounds the number of arrays with the same parities. [Finite parity count](CellParity.lean)

Fix a representative of a largest class and an ordered injection of the $m$ new labels into it. This fixes all the edges among the new vertices. The remaining induced graph either fails to match $H$ or yields one orbit of cross-edge arrays under $\operatorname{Aut}(H)$. Summing over the $U_k(N)_m$ choices and dividing by the number of fair completions gives
$$
 \Pr(\text{valid})\le
       U_k (N)_m n^b\,2^{-mc-\binom m2}.
$$
Here $b\ln n=o(n)$, $h=o(n)$, and $\ln N=O(k)=o(n)$. These estimates prove (3) even for one new column. In the high-order range $R(\lceil k/2\rceil,k)\le n^{1-\eta}$, the singleton cells give $c=n-o(n)$, so the coefficient in the cross-edge exponent can be taken to be $\ln 2-o(1)$.

There is an unconditional construction at the adjacent threshold. Fix **any** largest $(k-1)$-avoider on $n=M_{k-1}$ vertices. Every one of its $2^n$ stars is legal at threshold $k$. Each unrooted isomorphism class on $n+1$ vertices can account for at most $(n+1)n^b2^{n-c}$ of those stars, by the same orbit count. Consequently there are $\exp(\Omega(n))$ pairwise nonisomorphic valid one-vertex extensions of this *same* prescribed coloring, and a fair star hits any prescribed one of their classes with probability at most $\exp(-\Omega(n))$. The classical lower bound ensures $n\ge e^{ak}$ for any fixed $a<(\ln2)/2$ and large $k$. These extensions have order $M_{k-1}+1$. Proving that enough of them can continue growing to $M_k$ is an open step.

Shelah's induced-subgraph theorem already implies the lower bound on the number of types alone. Choose the red neighbors of the new vertex to be each of the subsets inducing pairwise nonisomorphic graphs. Those extensions are distinct with the new vertex marked, and forgetting the mark identifies at most $n+1$ marked types. Estimate (3) also controls the probability of hitting each individual type when the star is uniform. [Shelah's theorem](https://doi.org/10.1006/jcta.1997.2845)
