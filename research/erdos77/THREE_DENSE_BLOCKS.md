# Three blocks with almost all cross edges red

Write $q=\lceil k/3\rceil$ and use natural logarithms. In a red-blue coloring with no monochromatic $K_k$, let $A,B,C$ be disjoint blocks of equal order $w$. Suppose each of the three cross pairs has blue density at most $\delta_k$. If $\delta_k=o(\log k/k)$, then
$$
w\le e^{o(k)}R(q,k).
$$
Precisely, for every sequence $\delta_k\ge0$ with $k\delta_k/\log k\to0$ and every fixed $\eta>0$, such blocks satisfy $w<e^{\eta k}R(q,k)$ for all sufficiently large $k$, uniformly over the colorings. The same conclusion holds with the colors reversed. This uses the same near-complete pair estimate as the two-block argument for predictable cuts. [Predictable cuts](PREDICTABLE_CUTS.md)

## Selecting one clique with two large common neighborhoods

The following dependent random choice step treats one or two target blocks. Fix $\gamma>0$. Suppose the source and all target blocks have the same order $v\ge e^{\gamma k}R(q,k)$, and every pair from the source to a target has blue density at most $\epsilon=o(1)$. If $\epsilon=0$, the source contains a red $K_q$ and all target vertices are common red neighbors. Otherwise choose a constant
$$
D\ge\max\{8,64\log(4)/\gamma\}
$$
and, for sufficiently large $k$, put $p=1-4\epsilon$, $d=1-D\epsilon\in(0,1)$, and $s=\lceil \log(v)/\log(1/d)\rceil$. In the source keep vertices having red degree at least $pv$ to each target. At most a quarter of the source can fail each individual degree test, so at least $v/2$ vertices remain.

Sample $s$ vertices independently with replacement from each target. Let $X$ consist of the retained source vertices adjacent in red to all sampled vertices. Its expected size is at least $(v/2)p^{2s}$, since there are at most two targets. The host has order less than $R(k,k)\le4^k$. Using $-\log p\le8\epsilon$ and $-\log d\ge D\epsilon$ gives
$$
-2s\log p\le16\log(v)/D+16\epsilon
\le\gamma k/4+o(1).
$$
Consequently $\mathbb E|X|>R(q,k)+1$ for all sufficiently large $k$.

Call a red $q$-clique of the retained source bad if it has fewer than $vd^q$ common red neighbors in at least one target. Each bad clique survives in $X$ with probability at most $d^{qs}$ by considering one target in which it is deficient. The expected number surviving is at most $\binom vq d^{qs}\le1/q!$. Thus some outcome leaves at least $R(q,k)$ source vertices after removing one vertex from every surviving bad clique. These vertices contain a red $K_q$, since the host contains no blue $K_k$. That clique has at least $vd^q$ common red neighbors in **each** target. With $D$ fixed and $q\le k$, the fraction $d^q$ is at least $\exp(-2D\epsilon k)$ for all sufficiently large $k$.

## Joining all three cliques

Suppose, toward a contradiction, that $w\ge e^{\eta k}R(q,k)$ along infinitely many indices. Apply the step with $\gamma=\eta$, source $A$, targets $B,C$ and $\epsilon=\delta_k$. At indices with zero error the construction can use the full targets. Otherwise the resulting common red neighborhoods $B',C'$ each have at least $w\exp(-2D\delta_k k)$ vertices. Their cross blue density is at most
$$
\frac{\delta_k w^2}{|B'||C'|}
\le\delta_k\exp(4D\delta_k k)=o(1).
$$
For positive $\delta_k$, eventually $\delta_k\le\log k/k$ and $4D\delta_k k=o(\log k)$, which proves the last limit.

Let $u=\min\{|B'|,|C'|\}$. To thin to equal orders, keep the smaller neighborhood and choose a uniform $u$-subset of the larger. Its expected cross blue density with the smaller set is the density before thinning, since each vertex of the larger set is sampled with probability $u$ divided by that set's size. Fix a choice having density at most this expectation. This preserves adjacency in red to the first clique. The orders remain at least $w\exp(-2D\delta_k k)$, and hence $u\ge e^{\eta k/2}R(q,k)$ for large $k$. All these comparisons use integer set sizes directly.

Apply the selection step with $\gamma=\eta/2$, one thinned neighborhood as source and the other as target. Its blue cross density is $o(1)$. The step gives a second red $K_q$ with at least $u\exp(-o(k))>R(q,k)$ common red neighbors in the target. Those neighbors contain a third red $K_q$ by the exclusion of blue $K_k$. All three cliques are pairwise joined in red, giving a red clique on $3q\ge k$ vertices, a contradiction.

## A red join at the lower comparison order

Take three disjoint copies of a coloring on $R(q,k)-1$ vertices avoiding red $K_q$ and blue $K_k$. Color every cross edge red. Every blue clique lies in one block. Every red clique has at most $q-1$ vertices per block, and $3(q-1)<k$ for $q=\lceil k/3\rceil$. The join therefore avoids monochromatic $K_k$ and realizes $w=R(q,k)-1$ at zero cross error. For $k\ge4$ one has $q\ge2$, so the blocks are nonempty. This gives the matching exponential order throughout the stated error range. The upper proof uses the rate $\delta_k=o(\log k/k)$ to control the cross density after conditioning.
