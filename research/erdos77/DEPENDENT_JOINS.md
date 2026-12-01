# Correlated random joins at actual Ramsey records

Write $M_k=R(k,k)-1$. Take two labeled copies of any monochromatic-$K_k$-avoiding graph on $N=M_k$ vertices. Keep both interiors and color the $N^2$ cross edges randomly. Assume each cross edge has probability at least $w>0$ of each color. Let $\Gamma$ be a dependency graph on the cross edges. Any two disjoint collections with no $\Gamma$-edge between them have independent color vectors. Write
$$
 B=N^{-2}\sum_e(1+\deg_\Gamma(e)).
$$
The dependence within neighboring collections may be arbitrary. For example, each shared random variable can supply an arbitrarily correlated table of bits, and the tables may be independent of one another. Two cross edges that read a common table are then joined in $\Gamma$. The model also permits conditioning on shared public information if the hypotheses hold for the conditional law with uniform bounds. Pairwise independence alone gives no such guarantee for collections.

Fix $1<\tau<2$ and let $k$ run through records of $\ln M_k-\alpha k$ among indices $2,\ldots,k$. Put $a=\alpha(1-\tau/2)$ and $\xi=\ln(1/w)$. If
$$
 \limsup_{k\to\infty}\frac{\ln B}{k}
 <\min\{a,\,2a-\tau\xi/2\},                                       \tag{1}
$$
then, with probability at least $1-\exp[-\exp(\Omega(k))]$, the join contains $e^{\Omega(k)}$ vertex-disjoint monochromatic cliques of size at least $\lfloor\tau k\rfloor$, all of the same color. The constants can be chosen uniformly over the extremizers and cross-edge laws given fixed slack in (1). The law may depend on the full labeled seed. The independent-edge case follows from the earlier record construction. [Independent joins at Ramsey records](RECORD_GLUE.md)

For fair marginal colors and $B=e^{o(k)}$, every $\alpha>\ln\sqrt2$ permits some $\tau>1$ in (1). This gives an unconditional restriction on constructive lower bounds. Fix integers $g\ge2$, $s\ge1$ with $g^{1/s}>\sqrt2$. A method cannot, at all sufficiently large $k$, join $g$ copies of a true $k$-extremizer into a $(k+s)$-avoider with probability at least $\exp[-\exp(o(k))]$ under these marginal and dependency hypotheses. Otherwise existence alone gives $M_{k+s}\ge g M_k$ eventually. Iteration in each residue class gives $\liminf M_k^{1/k}\ge g^{1/s}$. Choose $\ln\sqrt2<\alpha<(\ln g)/s$. There are infinitely many $\alpha$-records, since $\ln M_k-\alpha k$ is unbounded above. Just two of the copies now give an oversized clique with the probability in (1). If the average-degree bound is stated on all cross edges at once, restricting to a fixed pair of copies increases it by at most $\binom g2$. In particular this argument applies to attempted one-step doubling.

## Choosing cliques with bounded vertex and pair probabilities

Take a colored graph on $n$ vertices, $q\to\infty$, $L=R(q,q)$, and $p=4L/n\le1$. There is a color and a distribution $\nu$ on its $q$-cliques such that for all sufficiently large $L$,
$$
 \Pr_\nu(v\in C)\le\frac{16q}{n},\qquad
 \Pr_\nu(u,v\in C)\le\frac{1024\binom q2L}{n^2}\quad(u\ne v),
 \qquad
 \Pr_\nu(S\subseteq C)\le3p^{|S|}.                                \tag{2}
$$

Allow deletion of at most $\lfloor n/16\rfloor$ vertices and prohibition of at most $\lfloor n^2/(1024L)\rfloor$ unordered pairs. A permitted clique avoids all deleted vertices and contains no prohibited pair. For each color choose the deletions and prohibitions minimizing the chance that an independent Bernoulli-$p$ vertex sample contains a permitted $q$-clique of that color. Use one sample for both choices. Outside the two vertex deletions its expected size is at least $7pn/8=7L/2$, so it has at least $2L$ such vertices with probability $1-o(1)$. The expected number of sampled pairs prohibited by either choice is at most $2p^2n^2/(1024L)=L/32$. With probability greater than $2/3$, both the vertex lower bound and the upper bound of $L$ sampled prohibited pairs hold. Remove at most one sampled vertex per such pair, choosing an endpoint whenever both remain. At least $L$ vertices survive, giving a permitted clique of some color. The two minimized success probabilities sum to more than $2/3$. Fix a color whose minimum is at least $1/3$.

For each choice of deletions and prohibitions, condition on success for that color and choose its first permitted $q$-clique in a fixed ordering. Every resulting law satisfies the last bound of (2), since the sample had to contain $S$. To obtain both other bounds at once, assign arbitrary nonnegative weights to all vertices and all unordered pairs with total weight one. Delete the allowed number of heaviest vertices and prohibit the allowed number of heaviest pairs. If the weights on the two kinds of objects sum to $z_1,z_2$, each remaining vertex has weight at most $16z_1/n$ and each remaining permitted pair has weight at most $1024Lz_2/n^2$. This follows by dividing the respective total by one more than the number of removed objects. In every permitted clique the sum of its vertex weights divided by $16q/n$, plus its pair weights divided by $1024\binom q2L/n^2$, is at most $z_1+z_2=1$.

Apply finite minimax to the resulting matrix. Its rows are the conditioned laws and its columns are the individual vertices and pairs, with entries their incidence probabilities divided by the corresponding bounds in (2). For every probability distribution on the columns there is a row with weighted value at most one, as just shown. Hence a mixture of rows has value at most one in every column. This mixture retains the all-subset bound and proves (2).

## Finding a clique across a matched pair of vertex sets

Temporarily use $n$ for the common order of the two identical interiors being joined. Write $B_0$ for the average closed-neighborhood size of the dependency graph restricted to their $n^2$ cross cells. Use the same law (2) for each interior. Independently sampled cliques determine a rectangle $U=C_1\times C_2$ of $q^2$ cross cells and give it probability $b_U$.

First discard rectangles containing an adjacent pair of cells in the dependency graph. Put $v_0=16q/n$ and $v_1=1024\binom q2 L/n^2$. The discarded mass is at most
$$
 n^2B_0\max\{v_0v_1,v_1^2\}.                                       \tag{3}
$$
Indeed, two distinct cells in one row or column need one selected vertex on one side and two on the other. Cells in different rows and columns need two on each side. These probabilities multiply across the sides. The count of ordered dependency pairs is at most $n^2B_0$.

The expected sum of closed-neighborhood sizes of all cells in a rectangle is at most $n^2B_0v_0^2=256q^2 B_0$. Discard rectangles where that sum exceeds $K=1024q^2B_0$. Their mass is at most $1/4$. In what follows suppose $q=\Theta(k)$, $A=\ln(n/L)$ and, for some $\delta>0$,
$$
 A-\ln B_0\ge\delta k,\qquad 2A-\ln B_0-\xi q\ge\delta k.          \tag{4}
$$
Equation (3) is $O(q^3B_0e^{-A}+q^4B_0e^{-2A})=e^{-\Omega(k)}$. The retained rectangles therefore have total mass at least $1/2$ for large $k$.

For a retained rectangle $U$, write $E_U$ for the event that all its cross cells have the chosen clique color and $P_U=\Pr(E_U)$. Its cells form an independent set in the dependency graph, so their colors are mutually independent and $P_U\ge w^{q^2}$. The nonnegative random variable
$$
 Y=\sum_{U\text{ retained}} b_U\,\mathbf1_{E_U}/P_U
$$
has expectation at least $1/2$.

Fix one retained $U$. The union of the closed dependency neighborhoods of its cells forms a bipartite graph $F$ with at most $K$ edges on the two vertex sets. For a second retained rectangle $V$, the cells in $V\setminus F$ are jointly independent of the cells in $U$. The cells within $V$ are mutually independent. Dropping the requirements on the cells of $V\cap F$ gives
$$
 \frac{\Pr(E_U\cap E_V)}{P_UP_V}\le w^{-|V\cap F|}.
$$
If $V\cap F$ is empty the covariance is zero. Otherwise write $i,j$ for the numbers of incident row and column vertices in $V\cap F$, and $h$ for its maximum matching size. This subgraph of $K_{q,q}$ has at most $qh$ edges. The cyclic shifts of two enumerations of the sides partition $K_{q,q}$ into $q$ matchings, each contributing at most $h$ edges. Also it has an edge cover with $i+j-h$ edges. Start with a maximum matching and add an incident edge for each unmatched vertex. No two unmatched vertices are adjacent.

For specified $i,j,h$, there are at most $K^{i+j-h}$ choices of an ordered list of the covering edges from $F$. Count only lists with $i$ distinct row endpoints and $j$ distinct column endpoints. The law of a second random rectangle contains any fixed such endpoints with probability at most $9p^{i+j}$ by (2). This bounds the total candidate mass for the specified overlap before discarding any candidates. Thus the contribution to $\operatorname{Var}(Y)$ for this first $U$, divided by $b_U$, is at most the sum over $1\le i,j\le q$, $1\le h\le\min(i,j)$ of
$$
 9\exp\bigl[-(A-\ln K-\ln4)(i+j)+(\xi q-\ln K)h\bigr].             \tag{5}
$$
The sum includes $V=U$. If the coefficient of $h$ is nonpositive, use the first inequality of (4). If it is positive, use $h\le(i+j)/2$ and the second inequality of (4). Since $\ln K=\ln B_0+O(\ln k)$, in both cases (5) is at most $9e^{-\Omega(k)(i+j)}$. There are at most $q^3$ terms and $\sum_U b_U\le1$. Chebyshev's inequality now gives $\Pr(Y=0)\le e^{-\Omega(k)}$. Each positive term provides a monochromatic $K_{2q}$.

## The probability that every witness is absent

For each retained $U$, equation (5) also bounds the full sum
$$
 \sum_{V:\ V\cap F_U\ne\varnothing} b_V w^{-|V\cap F_U|}\le \varepsilon,
 \qquad \varepsilon=e^{-c_0k},                                    \tag{6}
$$
for a fixed $c_0>0$ and all sufficiently large $k$. Here $F_U$ is its closed dependency neighborhood as above, and the sum is over retained rectangles. The proof of (5) bounded exactly these nonnegative terms, before subtracting any product of expectations. In particular the term $V=U$ implies $b_U/P_U\le b_U w^{-q^2}\le\varepsilon$.

Set $z=\varepsilon^{-1/2}$. For each $U$ use a private coin, independent of the cross colors and the other coins, to activate $E_U$ with probability $z b_U/P_U\le1$. Let $X$ count the events that occur and are activated. Its mean $\mu$ is at least $z/2$. Join distinct witness indices if their sets of cells meet or are adjacent in $\Gamma$. This is a dependency graph for the activated event indicators because the two cross-color vectors queried by nonadjacent collections are independent, and their private coins are independent as well.

Let $\delta_0$ be the maximum sum of event probabilities at a witness's neighbors and $\Delta$ the sum of joint probabilities over unordered neighboring pairs. Equation (6) gives $\delta_0\le z\varepsilon$. For distinct neighbors $U,V$ their joint probability is at most $z^2 b_U b_V w^{-|V\cap F_U|}$. Summing over the ordered pairs, which also upper bounds the unordered sum, gives $\Delta\le z^2\varepsilon$. The general dependency-graph inequality of Janson, Theorem 2, yields
$$
 \Pr(X=0)\le \exp[-\mu+\Delta\exp(2\delta_0)]
 \le\exp[-z/2+\exp(2\sqrt\varepsilon)]
 =\exp[-\exp(\Omega(k))].
$$
If all unthinned witnesses are absent then $X=0$ for every outcome of the private coins. This proves the same bound for absence of a $K_{2q}$ of the chosen color. [Janson, *New versions of Suen’s correlation inequality*, Theorem 2](https://www2.math.uu.se/~svantejs/papers/sj121.pdf)

## Packing at record indices

The same probability bound holds when each edge is only assumed independent of the joint vector of all its nonneighbors. In fact (6) is the row condition of the clean-witness lemma. Its proof replaces the use of Suen's setwise hypothesis and leaves the clique distributions and estimates (1)–(5) intact. [Tail bound under the weaker hypothesis](CLEAN_WITNESS_TAIL.md)

Set $q=\lceil\lfloor\tau k\rfloor/2\rceil$. Partition the underlying labels of each copy in exactly the same way into $\lfloor e^{\eta k}\rfloor$ disjoint equal groups of size $n=\lfloor N/\lfloor e^{\eta k}\rfloor\rfloor$, dropping the remainder. At a record, $\ln(N/M_q)\ge\alpha(k-q)$. Replacing $M_q$ with $R(q,q)=M_q+1$ and allowing for the groups gives $A\ge(a-\eta-o(1))k$. The restricted average satisfies $B_0\le (N/n)^2B$ in every matched pair of groups because its closed-degree sum is at most that in the entire cross array. Thus $\ln B_0\le\ln B+(2\eta+o(1))k$.

Choose $\eta>0$ small enough that both inequalities of (4) have fixed positive slack under (1). This also ensures $p\le1$ eventually. Each pair of matched groups has the same internal coloring on its two sides and hence the same preferred color there. Its failure probability is $\exp[-\exp(\Omega(k))]$, uniformly. A union bound over the $\lfloor e^{\eta k}\rfloor$ groups shows that all succeed with probability at least $1-\exp[-\exp(\Omega(k))]$. At least half of the groups give the same color and their cliques are vertex-disjoint.

The theorem bounds success probabilities under the specified laws. A rare successful realization remains possible. Choosing a carefully tailored deterministic set of cross edges, or using correlations whose dependency graphs have much larger average degree, lies outside this obstruction. The unrestricted Ramsey root remains unresolved.
