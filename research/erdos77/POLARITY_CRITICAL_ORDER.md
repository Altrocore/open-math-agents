# The order of the adaptive polarity recoloring obstruction

Use the ordered binary polarity model in dimension $p=k-1$. At each position choose an independent uniform label $(a_i,b_i)$ with $a_i\ne0$ and $b_i(a_i)=1$. For $i<j$ the edge is red when $b_j(a_i)=0$ and blue otherwise. The pairing matrix on a red clique is lower triangular with ones on the diagonal. Consequently the original sample has no red $K_k$. [Bradač's ordered model, Section 3](https://arxiv.org/html/2605.28793v3#S3)

**Upper bound.** There is an absolute constant $C$ such that whenever $N\ge Ck2^{k/2}$, with probability tending to one over the labels, every choice of blue edges to recolor red leaves a monochromatic $K_k$. The choice can use all the labels. In the proof one may take $C=7000$.

A [leading-constant calculation](POLARITY_LEADING_CONSTANT.md) sharpens the upper bound and locates the original blue-clique threshold. The proof here finds a blue clique using specified bins and then uses separate positions to certify each of its edges. An edge is certified by an original $k$-set on which it is the only blue edge. [Four-anchor construction for a certified edge](POLARITY_PIVOTAL_EDGES.md#isolating-one-blue-edge)

## A binomial overlap bound

For $D\ge1$ and $t\to\infty$,
$$
\sum_{j=1}^t\binom tjD^{-j}2^{-j(t+1-j)/2}
\le 2^{-t/2+o(t)}. \tag{1}
$$
For $\min(j,t+1-j)\le\sqrt t$, the binomial factor is at most $t^{\sqrt t}$ and $j(t+1-j)\ge t$. On the remaining range the product is at least $\sqrt t(t+1)/2$, which dominates the bound $2^t$ on the binomial factor. Summing at most $t$ terms proves (1).

For ordinary uniform $t$-sets from a pool of size $M\ge D t2^{t/2}$, the probability of an intersection of at least $j$ is at most $\binom tj(t/M)^j$. For transversals of $t$ bins of size $U\ge D2^{t/2}$, it is at most $\binom tj U^{-j}$. In either case the factor $2^{\binom j2}$ from shared clique edges turns the overlap bound into the corresponding summand of (1).

## Finding a blue clique in the bins

Put $H=\lceil2^{k/2}\rceil$ and take $A=256$. Take a reservoir of size $AkH$ before the bins and another of the same size after them. Between the reservoirs put $k$ ordered bins, separated from each other by gaps of size $H$. The first eight bins have size $AkH$ each and the others have size $AH$ each. The total number of positions is at most $(11A+1)kH\le7000k2^{k/2}$. Use a deterministic choice of positions throughout.

Fix a nonzero covector $z$ and seek blue vertices with $z(a)=1$. On these labels put $u=b+z$. Then $u$ is uniform subject to $u(a)=0$, and a pair is blue precisely when the later $u$ reads zero on the earlier $a$.

Use the first eight bins for four successive pair selections. At rank $r\in\{0,1,2,3\}$ let $W$ be the span of the previously selected first vectors. In each of the next two bins retain $z(a)=1$, $a\notin W$ and $u|_W=0$. The qualification probability is at least $2^{-r}/4$ uniformly. For $r>0$, the cosets of $W$ have equal numbers of lifts with $z(a)=1$, since $W$ contains a previously selected vector. The projected first coordinates of the qualifying labels are thus uniform among the nonzero vectors of $V/W$. At rank zero they are uniform on $z(a)=1$. In both cases the projection support has size at most $2^{p-r}$. [Birthday step and quotient law](NOISY_ORDERED_POLARITY.md#large-dimensions-and-the-birthday-step)

With probability tending to one each of the two bins has $\Omega(kH)$ qualified positions. The expected number of pairs, one from each bin, with identical first projection is $\Omega((kH)^2 2^{-p+r})=\Omega(k^2)$. The matching indicators are pairwise independent even when two pairs share a position, since a uniform projection has constant matching probability. Thus the variance is at most the mean, and a matching pair exists with probability tending to one. Its internal edge is blue by the zero diagonal, and its edges to the earlier pairs are blue by the filter. It adds exactly one dimension to $W$. The four steps give the first eight vertices with probability tending to one.

In each remaining bin apply the same filter at rank four. The qualification probability is at least $1/64$. With probability tending to one, every remaining bin has at least $U=\lfloor AH/128\rfloor\ge 2^{(k-8)/2}$ qualifying positions. Conditional on the qualification indicators, the first $U$ labels in each bin have independent projections with the zero-diagonal law in dimension $P=p-4=k-5$. Write $t=k-8$. We need a blue transversal of these $t$ bins, and $P-t=3$.

For one proposed transversal, call it certified if every forward pairing is zero and both lists of projected labels are linearly independent. The first vectors are independent with probability at least $c_0=\prod_{i\ge1}(1-2^{-i})>0$. Given them, the forward zero constraints have probability $2^{-\binom t2}$. The $j$th covector is then uniform on the annihilator of the first $j$ vectors. Exposing the covectors in reverse order, the span of the $t-j$ later independent ones lies in that annihilator. Each new covector leaves that span with probability $1-2^{t-P}=7/8$. So the certification probability is at least
$$
c_0(7/8)^t2^{-\binom t2}. \tag{2}
$$

Given the labels of a certified transversal, expose the unshared labels of a second proposed transversal in forward order. Each new first vector must annihilate the later shared covectors, which are independent. This has probability at most $2^{-f}$ if there are $f$ later shared covectors, since the first vector is uniform among nonzero vectors. On histories eligible for certification the new covector must then vanish on all preceding first vectors as well as its own, which costs at most $2^{-d}$ with $d$ preceding vectors. Every required pair with an unshared endpoint is counted once. Thus with $j$ shared labels the conditional completion probability is at most $2^{-\binom t2+\binom j2}$. [Ordered completion argument](NOISY_ORDERED_POLARITY.md#a-residual-clique-calculation)

Disjoint proposals give independent events. By (1) and (2), the relative variance of the certified count is at most
$$
c_0^{-1}(8/7)^t 2^{-t/2+o(t)}=o(1)
$$
because $8/7<\sqrt2$. This supplies the desired transversal with probability tending to one. Together with the eight prefix vertices it is a blue $K_k$. All this selection uses the bin labels alone.

## Certifying the blue edges

Condition on the bin labels, hence on a selected blue clique with one vertex per bin. To certify an edge $xy$ of that clique with $x<y$ and $a_x\ne a_y$, use the reservoir before all bins and the gap immediately after the bin containing $x$. The gap lies before $y$. These blocks are independent of the conditioned bin labels.

Put $d=a_x+a_y$ and $J=\ker b_x\cap\ker b_y$. Seek $u$ in the first block and $v$ in the gap such that
$$
a_u\in J\setminus\{0,d\},\qquad a_v=a_u+d,\qquad
b_v(a_u)=b_v(a_x)=0.
$$
The four positions $u,x,v,y$ have only the blue edge $xy$ and their first vectors span dimension three. Since $b_y(a_x)=b_y(a_y)=1$, the vector $d$ is in $\ker b_y$ and the only possible members of $\operatorname{span}(a_x,a_y)$ in $J$ are $0,d$. Thus the three constraints on $b_v$, including its diagonal, are independent. The probability that a specified pair works is $|J\setminus\{0,d\}|/[4(2^p-1)^2]\asymp2^{-p}$. [Details of the four-anchor construction](POLARITY_PIVOTAL_EDGES.md#isolating-one-blue-edge)

Split both blocks into $\ell=\lceil20\log_2 k\rceil$ disjoint groups of nearly equal sizes and test the correspondingly indexed groups together. For two such groups of sizes $L_1,L_2$, the working-pair count has mean $\mu\asymp L_1L_22^{-p}=\Omega(k/\ell^2)$. Disjoint pairs are independent. For overlapping pairs the joint probability is at most $(2^p-1)^{-2}$, since conditional on the shared label each match prescribes an exact first vector. The variance divided by $\mu^2$ is at most $1/\mu+O(1/L_1+1/L_2)=o(1)$. Each trial succeeds with probability at least $1/2$ for large $k$. Conditional on $x,y$, the $\ell$ trials use disjoint labels, so failure has probability at most $2^{-\ell}$. A union bound over the selected clique's edges gives all four-anchor configurations with probability tending to one. For an edge with $a_x=a_y$, use just its endpoints as anchors, whose first vectors span dimension one.

Choose the configurations without using the last reservoir. Conditional on the choices, to complete any edge retain in that reservoir the labels with first vector outside the anchor span and covector annihilating that span. Each label qualifies independently with probability at least $1/16$ for large $k$. Its projection has the original unit-diagonal law in dimension $k-4$ or $k-2$, according to the anchor rank. In either case we want a full-rank red clique of that dimension $t'$. Except with exponentially small probability the pool size $M$ is at least $AkH/32\ge t'2^{t'/2}$. The full-rank clique calculation gives one-set success probability at least $c_0 2^{-\binom{t'}2}$ and the same conditional completion bound as above. Using ordinary uniform sets in (1), its relative variance is at most $c_0^{-1}2^{-t'/2+o(t')}$. A union bound over all edges of the selected blue clique gives a completion for each, even though they can share reservoir vertices. [Full-rank red clique estimate](POLARITY_PIVOTAL_EDGES.md#a-full-rank-red-clique)

On this single event, either every edge of the selected clique stays blue or some edge turns red. In the second case that edge's completion becomes a red $K_k$, and further blue-to-red edits only preserve it. This proves the claimed upper bound for every adaptive choice of edges.

## Avoidance below the critical order

Fix $0<\delta<1$ and take $p=k-1$. If
$$
N\le (1-\delta)\frac{k}{e\sqrt2}2^{k/2},
$$
the original sample avoids monochromatic $K_k$ with probability tending to one. Red avoidance is deterministic by the triangular rank bound. For blue avoidance we use the rank-sequence count from the proof of Bradač's Lemma 3.1, written as a probability estimate for iid labels. His Theorem 1.5 at equal thresholds already gives the same leading constant as an existential lower bound. [Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

Expose the labels on a specified ordered $k$-set. At step $j$, let $r$ be the rank of the preceding first vectors and let $d=j-1-r$ be the number of earlier dependent steps. If the new first vector lies outside the old span, then requiring its functional to read one at all preceding first vectors has conditional probability at most $2^{-r}$. Indeed, requiring it on a basis gives $r$ independent equations in addition to the diagonal equation. Relative to the fair factor $2^{-(j-1)}$, this costs a factor of at most $2^d$.

At a dependent step the new first vector is in the old span with probability at most $2^r/(2^p-1)$. Given it, the $r$ equations from the old basis have probability at most $2^{1-r}$ under the diagonal constraint. Thus the probability of dependence and the required blue edges together is at most $2^{1-p}/(1-2^{-p})$. Its factor relative to $2^{-(j-1)}$ is at most $2^{j-p}/(1-2^{-p})$.

Prescribe a set of $h$ dependent steps. A dependent step $j$ contributes one extra factor of two at each later independent step. The number of such steps is $k-j$ minus the number of later dependent steps. Multiplying the factors and summing over patterns yields
$$
\Pr(\text{the specified set is blue})
\le
2^{-\binom{k}{2}}
\sum_{h=0}^k \binom{k}{h}
\left(\frac{2^{k-p}}{1-2^{-p}}\right)^h
2^{-\binom{h}{2}}.
$$
The sum includes infeasible patterns, which can only enlarge the upper bound. At $p=k-1$ its $h$th term is at most $(4k)^h2^{-h(h-1)/2}$. Completing the square in the base-two logarithm of this expression shows that the sum is $2^{O((\log k)^2)}$.

The expected number of blue cliques is therefore at most
$$
\binom Nk\,2^{-\binom{k}{2}+O((\log k)^2)}
\le
\frac{(1-\delta)^k}{\sqrt{2\pi k}}\,
2^{O((\log k)^2)}(1+o(1)),
$$
by Stirling's formula. It tends to zero, and Markov's inequality gives the stated avoidance.

## Typical pivotal edges at the critical order

Let $p=k-1$ and $N\ge64k2^{k/2}$. With probability tending to one, all but $o(N^2)$ original blue edges are red-pivotal. Consequently, if each original blue edge is independently recolored red with probability $q_k$ and $q_kN^2\to c\in[0,\infty]$, the probability of a red $K_k$ tends to $1-e^{-c/4}$.

For a fixed original blue edge $x<y$, condition on its endpoint labels. Write $H=\ker b_y$. Since $b_y(a_x)=1$, we have $V=H\oplus\langle a_x\rangle$. Among vertices strictly between the endpoints, retain those with $a\in H\setminus\{0\}$ and $b(a_x)=0$. The retention probability is $(2^{p-1}-1)/(2(2^p-1))$, and, conditional on the retention indicators, the retained labels $(a,b|_H)$ are independent with the unit-diagonal law on $H$. Every retained vertex has a red edge to each endpoint. A full-rank red $K_{p-1}$ in this middle sample therefore certifies pivotality.

Exclude the $O(N^2/k^{1/4})$ pairs with fewer than $\lfloor N/k^{1/4}\rfloor$ positions before $x$, between $x$ and $y$, or after $y$. Also exclude pairs sharing a first coordinate or sharing a covector. The expected number of these pairs is at most $2\binom N2/(2^p-1)$. One of the three gaps has at least $N/4$ positions for large $k$. Use the middle quotient above when the middle gap is largest. When the last gap is largest, the four-anchor construction in the first two gaps has expected witness count $\Omega(N^2 k^{-1/2}2^{-p})$, which is at least of order $k^{3/2}$. For gap sizes $A,B$, the pair-count argument gives relative variance $O((AB2^{-p})^{-1}+A^{-1}+B^{-1})=o(1)$ uniformly in the distinct endpoint labels. After selecting the anchors, filter the independent last gap by their rank-three span. When the first gap is largest, reverse the order and exchange vectors with covectors. This involution preserves the law and all edge colors, so the last-gap argument applies.

In each quotient construction the retention probability is at least $1/16$ for large $k$. A binomial concentration bound supplies at least $\lfloor N/128\rfloor$ independent quotient labels with probability $1-o(1)$. For quotient dimension $t\in\{k-4,k-2\}$, this is enough for $t$ bins of size $U=\lceil 2^{t/2}\rceil$. The unit-diagonal transversal second moment has relative variance at most $c_0^{-1}\sum_{j=1}^t\binom tj U^{-j}2^{\binom j2}=o(1)$, where $c_0=\prod_{i\ge1}(1-2^{-i})$. The failure probability is therefore $o(1)$ uniformly for each eligible original blue edge. Expectation and Markov's inequality give $o(N^2)$ nonpivotal blue edges in probability.

The blue edge density tends to $1/2$ in probability, since disjoint pairs use independent labels, and initially there is no red $K_k$. If $E_B$ and $E_*$ count original blue and red-pivotal edges, respectively, the conditional probability of no red $K_k$ lies between $(1-q_k)^{E_B}$ and $(1-q_k)^{E_*}$. Both counts are $(1/4+o_{\Pr}(1))N^2$, giving the stated limit.
