# How much of a Ramsey coloring must be prime?

Let $M_k=R(k,k)-1$. A module in a graph is a set to which each outside vertex sends edges of a single color. The color may vary with the outside vertex. A graph on at least four vertices is prime if its only nonempty modules are the singletons and the entire graph. Write $p(G)$ for the largest order of an induced prime subgraph, taking zero if there is none, and $P_k$ for the maximum of $p(G)$ over all colorings avoiding a monochromatic $K_k$.

Two comparisons hold, with absolute constants.

1. Every coloring $G$ of order $M_k$ avoiding a monochromatic $K_k$ contains an induced prime subgraph on at least $2^{-97}M_k$ vertices for all sufficiently large $k$. In particular $\log M_k-\log P_k=O(1)$. The existence and value of the diagonal Ramsey root are equivalent to the existence and value of the prime-coloring root.
2. Put $D_k=R(\lceil k/2\rceil,k)$. Over **all** colorings avoiding a monochromatic $K_k$, the largest possible value of $|G|-p(G)$ is $\Theta(D_k)$. In particular, on any sequence where $\liminf M_k^{1/k}>2.406821$, every largest coloring has a prime induced subgraph on all but an exponentially small fraction of its vertices. The numerical threshold uses the Lu–Wang off-diagonal bound. The elementary binomial bound alone gives $3\sqrt3/2$ in its place. [Lu and Wang, Section 2](https://arxiv.org/html/2609.14525v1#S2) · [Exact numerical comparison](verify_weighted_spines.py)

## The decomposition

Recursively partition any graph of order at least two into modules so that the quotient is either prime or has two vertices. To obtain one such partition, start with singleton parts. Whenever the current quotient has a nontrivial proper module, merge the parts it indexes. Every part remains a module, all edges between two parts have one color, and the quotient order strictly decreases while remaining at least two. A three-vertex graph always has a two-vertex module. Repeat this construction inside each nonsingleton part. Every node of the resulting tree is a module of the original graph. Choosing one vertex per child induces the parent's quotient. This is a version of modular decomposition. [Prime graphs and homogeneous sets](https://web.math.princeton.edu/~mchudnov/largeprime.pdf)

Let the two ranks of a node be its maximum red and blue clique orders. Along every parent-to-child step at least one rank decreases strictly. Indeed, a single vertex in a sibling extends every clique of its incident color in the chosen child. Thus a path contains at most $2(k-1)$ internal nodes. Incomparable nodes are pairwise disjoint, with a single color on every pair of nodes. A monochromatic clique of such nodes yields a clique of that color in the original graph by taking the union of same-color cliques from its nodes.

## A prime induced subgraph at the same exponential rate

Choose a fixed integer $d\ge2$ and put
$$
 t=\lceil k/d\rceil,\qquad U=R(t,k),\qquad H=2U+1,\qquad B=R(d,d).
$$
Call a node large if its order is at least $H$. Each large node has cliques of order $t$ in both colors. Any antichain of large nodes has fewer than $B$ members, since $d$ of them forming a same-color clique in the quotient would give $dt\ge k$ vertices of that color. The large nodes form a tree with fewer than $B$ terminal nodes and at most $2kB$ nodes in total.

For a parent with at least $H$ children, every descent costs at least $t$ in the sum of the ranks. At least $U$ siblings meet the chosen child in one color. Their representatives contain a $t$-clique in that very color, since a $K_k$ in the opposite color is already forbidden. It extends any matching clique inside the chosen child. Each root-to-leaf path therefore visits at most $2d$ parents of arity at least $H$. There are at most $2dB$ such parents, by covering the large-node tree with paths to its terminal nodes and extending each path to a leaf.

For $|G|\ge H$ partition its vertices by the first child of order less than $H$ encountered on their descent. A parent of arity less than $H$ contributes at most $H^2$ vertices to this partition. At a parent of high arity, each child of order between $B$ and $H-1$ has a $d$-clique of some color. Assign it one such color. Fewer than $U$ children can have either assignment, since $t$ matching representatives in that color would lift to a $dt$-clique. These children contribute at most $2UH$ vertices. Every smaller child contributes at most $B$, and the arity of this parent is at most $p(G)$, since its quotient is prime. Summing gives
$$
 |G|\le 2d B^2 p(G)+2kB(H^2+2UH). \tag{1}
$$
The same inequality is immediate if $|G|<H$.

For $x>0$ write $f(x)=(1+x)\log(1+x)-x\log x$. The binomial Ramsey bound gives $U\le \exp[(f(1/d)+o(1))k]$. Thus whenever $|G|\ge\exp(ak)$ for a fixed $a>0$, choosing $2f(1/d)<a$ makes the error in (1) exponentially smaller than $|G|$. At every extremal order use $d=25$ and the classical lower bound $M_k\ge\exp[((\log 2)/2-o(1))k]$. The exact checks $26^{104}<2^{25}25^{100}$ and $100\binom{48}{24}^2<2^{97}$ give $2f(1/25)<(\log 2)/2$ and the stated fraction after absorbing the error in half the host. In particular, even allowing arbitrary depth of substitution, the construction must already use a prime quotient of comparable order to produce an exponentially large Ramsey coloring. [Exact replay](verify_prime_cores.py)

## The sharp order of the vertex loss

Take $h=\lceil k/2\rceil$ and $D=R(h,k)$. If $|G|\ge D$, choose a deepest node $T$ of order at least $D$. It contains an $h$-clique of each color. Outside vertices joined in red to $T$ form a set of size less than $D$, because otherwise this set also contains a red $h$-clique, giving $2h\ge k$ red vertices together. The blue analogue gives $|G\setminus T|<2D$. All children of $T$ have order less than $D$.

This time take $d=64$ in the definitions of $t,U,H,B$ above. Among the children of $T$ at most $B-1$ have order at least $H$, so these account for less than $BD$ vertices. Those of order between $B$ and $H-1$ account for at most $2UH$, by the same two-color assignment as before. Finally, among the children of orders from two to $B-1$, choose a monochromatic pair and assign its color. Fewer than $D$ children can receive either color, since $h$ matching representatives would lift to a $2h$-clique. Their combined order is at most $2BD$. The singleton children already contribute representatives of the quotient. If the quotient has just two vertices, charge both representatives to an additional constant. Including the outside vertices yields
$$
 |G|-p(G)\le(3B+2)D+2UH+2. \tag{2}
$$
If $|G|< D$, the upper bound is immediate. Since $D\ge R(h,h)\ge\exp[((\log 2)/4-o(1))k]$ and $2f(1/64)<(\log 2)/4$, we have $UH=o(D)$. The last inequality is equivalent to $65^{520}<2^{64}64^{512}$.

For the lower bound, take two copies of a coloring on $D-1$ vertices with red cap $h-1$ and blue cap $k-1$. Color all edges between the copies red. Every red clique has at most $2(h-1)<k$ vertices. Every blue clique stays in one copy. An induced prime graph meeting both copies could use at most one vertex from each, as otherwise its intersection with a copy would be a nontrivial proper module. Hence $p(G)\le D-1$ on this $2(D-1)$-vertex host. In particular the cost of insisting on a prime induced subgraph can genuinely be as large as $D-1$.

## Extending a prime coloring by one threshold

For $r\ge4$, start with any prime coloring $F$ whose two clique sizes are at most $r-1$. There is a prime coloring containing it as an induced subgraph, with $2r$ additional vertices and both clique sizes exactly $r$. If the two original caps are at most $r-2$, the output contains **exactly one** red $K_r$ and **exactly one** blue $K_r$, and they are disjoint.

Add a red clique $A=\{a_i:i\in\mathbb Z/r\mathbb Z\}$ and a blue clique $B=\{b_i:i\in\mathbb Z/r\mathbb Z\}$. Give $a_i$ red edges to $b_i,b_{i+1}$ and blue edges to every other vertex of $B$. All edges from $F$ to $B$ are red. All edges from $F$ to $A$ are blue except for a single red edge $p_0a_0$ at a chosen old vertex $p_0$.

A red clique in the new vertices meeting both $A,B$ has order at most three. A blue clique there meeting both has order at most $r-1$. A red clique meeting both $F,A$ uses only $p_0,a_0$ from those parts and at most one vertex of $B$. All other red cliques meeting $F$ gain at most one vertex in $B$, and a blue clique meeting $F$ gains at most one in $A$. These statements give both the cap bound and the exact counts when the original caps are at most $r-2$.

The graph on $A\cup B$ is prime. A module contained in one side cannot include two vertices, since their neighborhoods on the opposite side differ. If a module meets both sides, choose a member in $B$. All outside vertices of $A$ must be red to that member because they are red to the member in $A$. Thus at most two vertices of $A$ lie outside. Every outside vertex of $B$ must be blue to the inside vertices of $A$, since it is blue to the member in $B$. Its two red neighbors must therefore both belong to the at most two outside vertices of $A$. Distinct vertices of $B$ have distinct neighbor pairs in $A$, so at most one vertex of $B$ lies outside. At least three vertices of $B$ are now inside. An outside vertex of $A$ would have to be red to all three, which is impossible. All of $A$ and then all of $B$ lie inside.

Any module of the full graph intersects each of the prime graphs $F$ and $A\cup B$ in the empty set, one vertex, or the entire part. A module containing the whole new part must also contain each old vertex, since each sees both colors there. A module containing all of $F$ must contain $a_0$, which distinguishes old vertices, and then a second vertex of $A$, which distinguishes $a_0$ from an old vertex. It contains the whole new part. Finally a pair consisting of one old vertex and one $a_i$ is distinguished by some other $a_j$ with $j\ne0$; one old vertex paired with $b_i$ is distinguished by any other $b_j$. This proves primeness. The boundary $r=4$ for the two disjoint unique cliques is sharp. At $r=3$, each member of $B$ could have at most one red neighbor in $A$, and each member of $A$ at most one blue neighbor in $B$. That accounts for at most six of the nine cross edges.

Taking $r=k-1$ gives $P_k\ge P_{k-1}+2(k-1)$ for $k\ge5$. Taking a prime seed from (1) at $k-2$ instead yields prime graphs of order at least a fixed positive fraction of $M_k$ with just the two disjoint top cliques. Here one uses the bounded ratio $M_k/M_{k-1}$ twice. Such a prime coloring has no probability laws on maximum red and blue cliques with identical vertex marginals, since the only two cliques have disjoint supports. Exact extremality supplies that property in the previous result. [Consecutive ratio and common-marginal theorem](WEIGHTED_SPINE_TRANSFER.md)

## What is verified

Lean verifies clique lifting in simple graphs, rank costs, finite counting implications, the outside-module bound and the two-copy construction with its cap and deletion bounds. The tree construction, asymptotic assembly and one-threshold prime extension are given in the written argument. The pinned finite verifier independently checks primeness by closing each pair under vertices that distinguish its members. All 203 maximum-order graphs in the five selected McKay catalogues are prime at their full order. The red join of two copies of the 13-vertex $(3,5)$ example gives a 26-vertex $(5,5)$-avoider whose largest prime induced subgraph has exactly 13 vertices. Both caps and the prime order were checked directly. [Lean lemmas](PrimeCoreBounds.lean) · [Catalogue verifier](verify_prime_cores.py) · [McKay's catalogues](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

The reduction leaves a specific question about prime colorings. Their growth rates at different forbidden sizes must still be related strongly enough to establish convergence and identify the limit.
