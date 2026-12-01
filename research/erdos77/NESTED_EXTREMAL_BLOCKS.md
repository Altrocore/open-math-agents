# A single Spencer-order coloring containing genuine extremizers at proportional indices

Write $M_j=R(j,j)-1$ and $S_k=(\sqrt2/e)k2^{k/2}$. Fix any $0<\beta<\ln(\sqrt2)/(\ln4-0.14/e)=0.2596\ldots$. For each sufficiently large $j$, prescribe a particular extremal red–blue coloring $F_j$ on $M_j$ vertices that avoids a monochromatic $K_j$. There is one coloring of the pairs of positive integers with the following properties for every sufficiently large $k$. Put
$$
 N_k=\lfloor S_k\exp[-5\ln(k)/k]\rfloor,\qquad j(k)=\lfloor\beta k\rfloor.
$$

* The prefix $[N_k]$ has no monochromatic $K_k$.
* Inside the new vertices $[N_k]\setminus[N_{k-1}]$, disjoint induced copies of $F_{j(k)}$ cover all but fewer than $M_{j(k)}$ vertices. In particular at least $(1-1/\sqrt2-o(1))N_k$ vertices in the prefix lie in these prescribed copies.
* Across the most recent $\lceil\sqrt k\rceil$ such intervals, the copies together cover $(1-o(1))N_k$ vertices. Every copy there is a true extremizer at an index $j=\beta k+O(\sqrt k)$.

The indices are a fixed positive fraction of the host index. The hosts have the classical lower-bound order, while the prescribed blocks have their actual maximum orders. The block choices can differ in every slot if desired. The assertion is existence for any one family of choices. [Single-index extension bound](PLANTING_EXTREMIZERS.md) · [Earlier nested construction without these prescriptions](NESTED_RAMSEY_WITNESSES.md)

## Placing the blocks

Let $A=\ln4-0.14/e$ and fix $d>0$ with $\beta A<\ln(\sqrt2)-2d$. The uniform off-diagonal theorem gives $M_{j(k)}\le\exp[(\ln(\sqrt2)-d)k]$ for large $k$. Thus these blocks are exponentially smaller than the new interval, whose size is $(1-1/\sqrt2+o(1))N_k$. Place as many full copies as fit in each new interval, filling the remainder with singleton blocks. Start at a sufficiently large fixed index $k_0$. Earlier vertices can all be singleton blocks. All edges inside prescribed blocks are now fixed. No such block crosses a boundary $N_k$ at or above $k_0$.

At level $i\ge k_0$, every block in $[N_i]$ avoids monochromatic $K_{j(i)}$ since earlier prescribed indices are no larger. The finite rooted clique estimate therefore gives a uniform bound on the sum of the bad-event probabilities at level $i$ involving one fixed unassigned edge:
$$
 W_i(f)\le(2+o(1))\binom{N_i-2}{i-2}2^{-\binom i2}=O(i^{-11/2}).
 \tag{1}
$$
Indeed the rooted parameter in the single-index theorem is at most $D_i\le\exp[j(i)A+o(i)]$, so $i^2D_i/(N_i-i)$ tends to zero exponentially and its multiplicative cost tends to one. The last estimate follows from Stirling. With $N_i\sim S_i$, the unmodified order $S_i$ gives a rooted term $O(i^{-1/2})$, and the factor $\exp[-5\ln i/i]$ contributes $O(i^{-5})$ after raising it to the power $i-2$. [Rooted counting proof and uniform off-diagonal calculation](PLANTING_EXTREMIZERS.md) · [Gupta, Ndiaye, Norin and Wei, Theorem 1](https://arxiv.org/html/2407.19026v2#S1.Thmtheorem1)

## Avoiding cliques simultaneously at all levels

Fix a finite top index $K$, and color all unassigned pairs in $[N_K]$ independently and fairly. For each $i$ from $k_0$ to $K$, the bad events are monochromatic $i$-sets in $[N_i]$, one event per possible color and support. Omit events precluded by a prescribed edge of the opposite color. Also omit a support $Q$ at level $i$ if $|Q\cap[N_t]|\ge t$ for any $k_0\le t<i$. The first level at which a monochromatic forbidden clique appears would have a retained support. Thus avoiding the retained events suffices.

Every possible retained event has at least one random edge, since a monochromatic $i$-set cannot fit in a single prescribed block. Give an event $E$ of probability $p_E$ the weight $x_E=2p_E$. For any $h$-event, the number of its random edges lying in $[N_i]$ is at most $\binom{\min(i,h)}2$. This is immediate when $i\ge h$, and for $i<h$ follows from the pruning rule. Joining two events in the dependency graph when they share a random edge, equation (1) now bounds the sum of the weights of all neighbors of any event by
$$
 2\sum_{i\ge k_0}\binom{\min(i,h)}2\max_f W_i(f)
 \le O\!\left(\sum_{i\ge k_0}i^{-7/2}\right)<1/2
$$
for a sufficiently large $k_0$, uniformly in $K$ and in the prescribed colorings. Every $p_E$ is small by (1). The elementary product bound $\prod(1-x_{E'})\ge1-\sum x_{E'}$ verifies the asymmetric local lemma. Thus there is an acceptable coloring through every finite $K$. The finite nonempty sets of acceptable prefix colorings form the levels of a finitely branching tree under restriction. An infinite branch gives the asserted single coloring.

Finally, the prefix before the most recent $\lceil\sqrt k\rceil$ intervals has size $o(N_k)$ by the formula for $N_k$. The total vertices omitted from the copies in these intervals are at most $O(\sqrt k)\exp[(\ln(\sqrt2)-d)k]=o(N_k)$, which proves the covering statement. Along any subsequence on which $R(k,k)^{1/k}\to\sqrt2$, these constructed prefixes also have $\ln(M_k/N_k)=o(k)$. Establishing that for every index, or otherwise identifying the unrestricted growth rate, remains open.

## The same orders can exclude every prescribed block

For the same sequence $F_j$, there is a second infinite coloring with the same prefix orders $N_k$ and clique avoidance, in which $[N_k]$ contains **no induced copy** of $F_{j(k)}$ for any sufficiently large $k$. Thus at each proportional smaller index the same prescribed extremizer can either cover a positive fraction of the prefix by disjoint copies or be entirely absent, depending on the chosen coloring. These two infinite constructions have identical orders and forbidden clique sizes at the larger indices.

For the exclusion proof, use fair independent edges everywhere before conditioning, with no preassigned blocks. In a finite top prefix $[N_K]$, condition on avoiding the retained monochromatic events at all levels $k_0\le i\le K$ as above. For an event $A$ specified by values of a set of edges, its conditional probability is at most
$$
 \Pr(A)\prod_{E:\, E\text{ shares a variable with }A}(1-x_E)^{-1}.
$$
Indeed separate the constraints disjoint from the variables of $A$; their joint avoidance is independent of $A$. Then expose the avoidances of the remaining constraints successively in the denominator. Each has conditional probability at least $1-x_E$ by the usual local-lemma induction. All weights are eventually below $1/2$, so the logarithm of the product is at most twice the summed weights. [Conditional local lemma](https://arxiv.org/abs/1001.1231)

For one fixed labeled injection of an $m$-vertex prescribed coloring this gives a conditional occurrence probability at most
$$
 2^{-\binom m2}\exp\!\left[O\!\left(\binom m2\sum_{i\ge k_0} i^{-11/2}\right)\right]
 \le 2^{-\binom m2/2},
$$
after increasing $k_0$. Here (1), without prescriptions, bounds the total weight through each fixed edge uniformly in $K$. At level $k$ put $m=M_{j(k)}$. The ordinary random lower bound gives $m\ge\exp(c_\beta k)$ for some $c_\beta>0$. There are at most $N_k^m$ labeled injections to check; allowing all injections includes every isomorphic copy. Thus $m\ln N_k=o(m^2)$ and the conditional probability of any occurrence at that level is at most $\exp(-c m^2)$ for some $c>0$. The sum over all levels starting at $k_0$ is smaller than one for $k_0$ sufficiently large, independently of $K$. Finite existence and the finitely branching tree argument produce the second infinite coloring. The argument also works for prescribed patterns whose orders grow faster than $k$ at a rate making the same tail summable. This exclusion result concerns the constructed Spencer-order hosts. The corresponding claims for all largest hosts are outside the argument.
