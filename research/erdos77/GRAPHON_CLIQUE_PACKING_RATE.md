# Packing monochromatic cliques above the graphon sampling threshold

Let $G(n,W)$ be sampled from a fixed graphon $W$. Its vertex labels are independent uniform points of $[0,1]$. Given the labels, its edges are independently red with probability $W(x,y)$ and blue otherwise. Let $\Lambda$ be the limit of the $\binom t2$-th root of the probability that $t$ sampled vertices span a monochromatic clique. The [fixed-graphon rate theorem](FIXED_GRAPHON_RAMSEY_RATE.md) gives the occurrence threshold $b=\Lambda^{-1/2}$ at $n=\lfloor b^t\rfloor$.

**Theorem.** Fix $b>\Lambda^{-1/2}$. There are constants $\theta,c>0$ depending on $W,b$ such that, for all large $t$, with probability at least $1-e^{-cn}$, deleting any $\lfloor\theta n\rfloor$ vertices from $G(n,W)$ leaves a monochromatic $K_t$. On this event every maximal collection of vertex-disjoint monochromatic $K_t$'s has more than $\theta n/t$ members. Indeed, deleting the vertices of a smaller maximal collection would leave another clique. For $\Lambda<1$, one fixed color suffices throughout the assertion. The result concerns sampling from a fixed $W$.

## Cells that survive deletions

First suppose $\Lambda<1$. Put $a=\log b$, using natural logarithms. We use the finite construction in the [rate proof](FIXED_GRAPHON_RAMSEY_RATE.md#finding-a-finite-pattern-of-pair-probabilities). In one fixed color $U\in\{W,1-W\}$ it gives a symmetric matrix $M_{ij}=-\log p_{ij}\ge0$ with $p_{ij}>0$, and a positive probability vector $x$ on its $s$ remaining indices. Its cost $C=x^\top Mx$ is less than $2a$, and $(Mx)_i=C$ on these indices by minimization on the simplex. For any $\delta>0$ there are disjoint positive-measure cells $A_i$ with $U\ge p_{ii}$ almost everywhere on $A_i^2$, and with $U<p_{ij}$ on at most a $\delta$ fraction of $A_i\times A_j$ for $i\ne j$. The matrix and its cost are fixed before $\delta$ is chosen. Choose integers $k_i$ summing to $t$, with $|k_i-tx_i|\le1$.

Fix $0<\varepsilon<1$ and choose $0<\xi<\min\{(a-C/2)/2,\varepsilon a/8\}$. Set $\ell=\lfloor e^{\xi t}\rfloor$. The cells will depend on this fixed choice. Write $N_i$ for their sample sizes. With failure probability $e^{-\Omega(n)}$ all $N_i\ge 2d_0n$ for a constant $d_0>0$, and every empirical cross fraction with $U<p_{ij}$ is at most $2\delta$. For the counts use the binomial tail. Conditional on cell memberships, the labels in each cell are independent with their normalized cell law. Changing one label in $A_i$ changes its bad-pair fraction against $A_j$ by at most $1/N_i$, so the bounded-differences inequality gives an upper tail at most $\exp[-2\delta^2/(1/N_i+1/N_j)]$. There are finitely many cells. The within-cell lower bounds hold on all sampled pairs almost surely.

Fix labels satisfying these conditions. In any residual set retaining at least half of each $A_i$'s sample, the bad cross fractions are at most $8\delta$, and all remaining cell sizes $m_i$ are at least $d_0n$. The argument below is uniform in these residual sets.

## A distribution on candidate cliques

In each residual cell choose an independent uniform $\ell$-subset. We construct a random candidate $T$ using only labels and auxiliary randomness. It will have quotas $|T\cap A_i|=k_i$ and every cross pair in $T$ will satisfy $U\ge p_{ij}$.

For $s\ge2$, randomly order each subpool and divide it into $P=\lfloor\ell/L\rfloor$ disjoint packets of a fixed size $L$, discarding its remainder. Two packets from different cells are adjacent if all their $L^2$ pair probabilities meet the corresponding threshold. A fixed transversal of $s$ packets has failure probability at most $8\delta\binom{s}{2}L^2$ by the union bound. Each pair of individual positions from distinct cells is uniform in its residual rectangle. Choose $L$ as below, then $\delta$ so this bound is at most $1/8$. By Markov's inequality the packet graph has at least $P^s/2$ copies of $K_s$ with probability at least $3/4$.

On $sP$ vertices this clique density gives a complete $s$-partite subgraph with at least $\lfloor\gamma_s\log P\rfloor$ packets on each side, for a constant $\gamma_s>0$. Distinct subgraph parts use disjoint sets of original cell indices, since all cross pairs are adjacent and each original cell is independent. Thus each subgraph part occupies exactly one original cell. Choose $L>2/(\gamma_s\xi)$ so each cell supplies at least $t$ vertices for large $t$. This order of choices is valid because $\gamma_s$ depends only on $s$. [Nikiforov, *Graphs with many $r$-cliques have large complete $r$-partite subgraphs*](https://arxiv.org/abs/math/0703554)

On success choose $k_i$ vertices in each part by a fixed rule. For $s=1$ any $k_1$ vertices of the subpool suffice. Let $\nu$ be the resulting law conditional on success. For every vertex set $J$, containment in $T$ requires every vertex of $J$ to enter its cell's subpool. Sampling without replacement and conditioning at cost at most two give
$$
\nu\{T\supseteq J\}\le 2(\ell/(d_0n))^{|J|}.
\tag{1}
$$

## The conditional failure probability

Let $P_I$ be the conditional probability that $I$ is a clique of color $U$. For $I\subseteq T$ in a candidate, it is positive. Set $M_*=\max_{ij}M_{ij}$. For $|I|=j$ with cell counts $v_i\le k_i$, the two bounds
$$
\log(1/P_I)\le M_*\binom j2,\qquad
\log(1/P_I)\le\tfrac12v^\top Mv\le\tfrac12 j(t C+O(1))
\tag{2}
$$
follow from the pair thresholds, nonnegativity of $M$, and $(Mk)_i=tC+O(1)$. For each candidate $T$ sum over other candidates sharing an edge, including $T$ itself, and take
$$
R=\max_T\sum_{T':\,|T\cap T'|\ge2}\frac{\nu(T')}{P_{T\cap T'}}.
$$
For each $j$, (1) bounds the mass of intersections of size $j$ by $2\binom tj(\ell/(d_0n))^j$. For any fixed integer $J_0$, the sum weighted by the first bound of (2) for $2\le j<J_0$ is at most $\exp[-2(a-\xi)t+O_{J_0}(\log t)]$. By the second bound, the remaining sum is at most $2\sum_{j\ge J_0}\exp[-j((a-\xi-C/2)t-O(\log t))]$. Choose $J_0(a-\xi-C/2)>3a$. Our choice of $\xi$ now gives $R\le n^{-2+\varepsilon/2}$ for all large $t$.

Put $z=1/R$. Give every candidate $T$ an independent coin with success probability $z\nu(T)/P_T$. This is at most one by the diagonal term of $R$. Count candidates for which both the coin and all required edge trials succeed. Their mean is $z$. For distinct candidates sharing an edge, the joint probability is $z^2\nu(T)\nu(T')/P_{T\cap T'}$ by conditional independence of the edge trials. Summed over ordered overlapping pairs this is at most $z^2R=z$. Janson's inequality bounds the probability of zero successes by $\exp[-z^2/(z+z)]$. The absence of a clique implies zero successes for every choice of the extra coins. Thus each fixed residual set fails with conditional probability at most $\exp[-n^{2-\varepsilon}]$ eventually. [Janson and Warnke, *The lower tail: Poisson approximation revisited*, formula (2) with relative deviation one](https://arxiv.org/pdf/1406.1248#page=1)

There are at most $2^n$ residual sets. Conditional on the good labels, with failure probability at most $2^n\exp[-n^{2-\varepsilon}]$ they all contain a clique of color $U$ whenever they retain half of every cell. Deleting at most $\lfloor d_0 n\rfloor$ vertices retains that much of every cell. Including the label failure probability proves the theorem. The choice of cells and the constants $c,\theta$ may depend on the prescribed $\varepsilon$.

## The endpoint $\Lambda=1$ and a sharp example

For $\Lambda=1$ the [endpoint argument](FIXED_GRAPHON_RAMSEY_RATE.md#the-endpoint-cases-and-almost-sure-limit) gives, for every $d>0$, a positive-measure square $A^2$ where one color has mean probability at most $d/16$. Choose $d$ so that for all sufficiently large $m$, a graph of density at most $d$ on $m$ vertices contains a clique or independent set of size at least $(2/\log b)\log m$. [Erdős and Szemerédi, *On a Ramsey type theorem*, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf#page=2)

With failure probability $e^{-\Omega(n)}$ the square contains $m\ge |A|n/2$ vertices and their actual sparse-color density is at most $d/8$. Indeed, conditional on memberships, changing one of the $m$ independent labels changes at most $m-1$ realized pair colors if their independent uniform edge draws are fixed. The bounded-differences constants for density are $2/m$ per label and $1/\binom m2$ per edge draw. Their squared sum is $O(1/m)$. Every subset retaining at least $\lceil m/2\rceil$ of these vertices has density at most $d$, since $\binom m2/\binom{\lceil m/2\rceil}{2}\le5$ for large $m$. The density theorem gives a monochromatic $K_t$ in every such subset. Taking $\theta=|A|/4$ proves the claim.

The unconditional failure probability can have order $e^{-\Theta(n)}$. Split the label space into equal halves. Make every edge incident with the first half red and take probability $1/2$ on the second half's square. Here $\Lambda=1$ from the red square. Fix $1<b<\sqrt2$. With probability $2^{-n}$ all labels lie in the fair half. Conditional on this event, the expected number of monochromatic $t$-sets is $2\binom nt2^{-\binom t2}=o(1)$. Hence the probability of having no monochromatic $K_t$ is at least $(1-o(1))2^{-n}$, while the theorem bounds it above by $e^{-cn}$.

## Simultaneous edge recolorings

Fix $0<\kappa<1$ and $h=\lfloor n^{2-\kappa}\rfloor$. There are $\theta,c>0$ depending on $W,b,\kappa$ such that, with probability at least $1-e^{-cn}$, after deleting at most $\lfloor\theta n\rfloor$ vertices and marking at most $h$ pairs, a monochromatic $K_t$ remains with no marked pair. Both choices may use the entire realized coloring. Thus any recoloring of the marked edges preserves this clique. The guaranteed color is fixed in advance for $\Lambda<1$ and may depend on the choices for $\Lambda=1$. Larger values of $\kappa$ give smaller budgets and follow by inclusion.

For $\Lambda<1$ take $\varepsilon=\kappa/2$ in the conditional proof. Fix one of its residual sets and a mask $F$ of at most $h$ pairs. By (1), the probability under $\nu$ that a candidate contains a pair of $F$ is at most
$$
2h(\ell/(d_0n))^2\le n^{-\kappa+2\xi/a+o(1)}=o(1).
$$
Condition $\nu$ on avoiding $F$. The normalization increases the row bound $R$ by a factor of at most two. The same Janson proof therefore bounds the conditional failure probability by $\exp[-n^{2-\kappa/2}]$ eventually, using the slack in $R\le n^{-2+\varepsilon/2}$. There are at most
$$
2^n(h+1)\left(\frac{e\binom n2}{h}\right)^h
$$
choices of residual set and mask for all sufficiently large $n$. Their logarithmic count is at most $n\log2+O_\kappa(n^{2-\kappa}\log n)=o(n^{2-\kappa/2})$. The union bound on the good labels and their $e^{-\Omega(n)}$ failure bound give the claim.

For $\Lambda=1$ take the sparse square as above, choosing $d$ for the larger Erdős–Szemerédi coefficient $4/(\kappa\log b)$. On the good event every residual half of the occupied square has sparse-color density at most $5d/8$. Fix any such residual set of size $m'$ and any mask. Choose a uniform $r$-subset of it, where $r=\lfloor m'n^{-1+\kappa/2}/4\rfloor$. The expected number of marked pairs it contains is at most $h(r/m')^2\le1/16$. Its expected sparse-color density is at most $5d/8$. By Markov's inequality and a union bound, some $r$-subset contains no marked edge and has density at most $d$. Since $m'=\Theta(n)$, the chosen density coefficient times $\log r$ exceeds $t$ eventually. Erdős–Szemerédi gives the required untouched clique in either color. This deterministic argument holds for all masks on the same good event.

In particular, after the allowed vertex deletions every maximal edge-disjoint packing of monochromatic $K_t$'s has more than $h/\binom t2$ members. Otherwise the union of its edges would be an allowed mask, and an untouched clique could be added. After any allowed edge recoloring and up to $\lfloor\theta n/2\rfloor$ initial vertex deletions, every maximal vertex-disjoint monochromatic packing has more than $\lfloor\theta n/2\rfloor/t$ members, by reserving the rest of the deletion budget for its covered vertices.

## Changing sampling rules and local recoloring

Let $W_t$ be a sequence of graphons on the same label space, after any chosen measure-preserving relabelings. If $\|W_t-W\|_1\le n^{-\gamma}$ for a fixed $\gamma>0$, the occurrence and packing conclusions above the threshold for $W$ also hold with probability tending to one under $W_t$. Couple the two samples using identical labels and independent shared uniform variables for their edge decisions. The expected number of differing edges is $\binom n2\|W_t-W\|_1$. Markov's inequality shows that the number is at most $n^{2-\kappa}$ with probability tending to one, for any fixed $0<\kappa<\min(\gamma,1)$. Apply the simultaneous recoloring result for $W$. The argument gives a one-sided transfer of occurrence.

In particular, when $b>\sqrt2$ every fixed graphon samples, with probability at least $1-e^{-cn}$, a coloring whose distance in edge recolorings from every monochromatic-$K_t$-avoiding coloring exceeds $n^{2-\kappa}$, for any fixed $0<\kappa<1$. The constant can depend on $W,b,\kappa$. This constrains construction searches that start from such a sample and impose only a sparse set of edge changes.
