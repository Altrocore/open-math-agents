# The threshold for a typical pivotal blue edge

Use the ordered binary polarity model in dimension $p=k-1$. Set $T_k=k2^{k/2}/(e\sqrt2)$ and suppose $N/T_k\to B>0$. Call a blue edge pivotal if recoloring it alone creates a red $K_k$. Then the fraction of blue edges that are pivotal tends in probability to zero if $B<2$ and to one if $B>2$. [Ordered model and definition of pivotality](POLARITY_PIVOTAL_EDGES.md)

More precisely, the estimates below hold conditional on the labels of any fixed blue pair $x<y$ with distinct first vectors and distinct covectors. For $B<2$, the conditional probability of pivotality tends to zero uniformly in the positions and labels. For $B>2$, it tends to one uniformly provided there are at least $N/k^4$ positions before $x$, between $x,y$, and after $y$.

## A local repair for each original blue clique

There is also a local repair conclusion below the pivotal threshold. For each fixed $1<B<2$, with high probability **every** original blue $K_k$ on a set $C$ admits a set of $O_B(k)$ outside vertices whose deletion makes every generic edge of $C$ individually safe to flip. A generic edge has distinct first vectors and distinct covectors at its two endpoints. The deleted vertices may depend on $C$.

Choose a fixed positive integer $r$ so large that $B(B/2)^r<1$. A witness for a pivotal edge is a $k$-set with exactly that edge blue. A witness for an edge of $C$ meets $C$ only at its endpoints, since three vertices of $C$ span three blue edges. Conditional on all labels of $C$, the expected number of witnesses for any one of its generic edges is at most $(B/2)^k e^{o(k)}$, uniformly. Indeed the [pattern and two-endpoint orbit bounds](POLARITY_SPARSE_REPAIR.md#pattern-probabilities-and-conditioned-endpoints) apply to the prescribed single-blue-edge pattern, giving at most $2^{-\binom{k}{2}+O((\log k)^2)}$ per choice of $k-2$ outside positions. Conditional on $C$, witnesses with disjoint outside portions use independent outside labels.

Count an original blue $C$, an ordered list of $r$ generic edges of $C$ allowing repetition, and one witness for each edge with pairwise disjoint outside portions. For each list, summing the products of the conditional pattern probabilities over disjoint choices is bounded by the product of the individual sums. The expected count of all these configurations is at most
$$
B^k e^{o(k)}\,k^{2r}\big((B/2)^k e^{o(k)}\big)^r=o(1).
$$
With high probability, for each $C$ a maximal family with disjoint outside portions has fewer than $r$ members. Its outside vertices, at most $(r-1)(k-2)$ in total, meet every witness for every generic edge of $C$. Deleting them proves the assertion. Coordinating the deletions and several flips across the whole graph remains open for $\sqrt2<B<2$.

## One projection for all three intervals

Retain the vertices joined in red to both endpoints. A red $K_{k-2}$ on the retained vertices is equivalent to a pivotal completion. Put $H=\ker b_y$, and use the projection
$$
a'=\pi a=a+b_y(a)a_x,
\qquad b'=b|_H,
\qquad d=\pi a_y=a_y+a_x,
\qquad w=b_x|_H.
$$
Here $b_y(a_x)=1$. Both $d$ and $w$ are nonzero. Distinct first vectors give $d\ne0$. Since $b_x(a_x)=b_y(a_x)=1$, the only way $b_x$ can vanish on $H$ is $b_x=b_y$.

For retained positions $i<j$, the pairing changes under projection by $b_y(a_i)b_j(a_x)$. If $i<y$, the first factor is zero. Otherwise $j>x$ and the second factor is zero. The same argument preserves each retained label's unit diagonal. The [projection and forward-pairing lemma](PolarityNeighborhood.lean) are formalized over any field. Write $t=k-2=\dim H$. The base label law in $H$ takes a uniform nonzero first vector and then a uniform covector evaluating to one there.

* Before $x$, a retained vertex has $a\in\ker b_y\cap\ker b_x$. Its projected law is the base law conditioned on $w(a')=0$.
* Between $x,y$, retention requires $a\in H$ and $b(a_x)=0$. Its projected law is the base law.
* After $y$, retention requires $b(a_x)=b(a_y)=0$. Its projected law is the base law conditioned on $b'(d)=0$.

Indeed the restriction of a covector to $H$ has two lifts, with one of each value at $a_x$. Projection onto $H$ likewise has two lifts for each vector. These facts, together with the unit diagonal, give the conditional laws above. The retention probabilities in the first and last intervals are $(2^{p-2}-1)/(2^p-1)$, the latter by symmetry on covectors. In the middle the probability is $(2^{p-1}-1)/[2(2^p-1)]$. Thus they are all $1/4+O(2^{-p})$. Conditional on the indicators of retention, the projected labels remain independent and are governed by their three stated laws.

## A single full-rank clique

Consider a prescribed $t$-set of retained positions with $e$ before $x$, $m$ between the roots and $l$ after $y$, where $e+m+l=t$. First pretend that all $t$ labels are independent with the base law. A red clique then forces its first vectors to be a basis. Conditional on being red, this basis is uniform. This follows by exposing first vectors and observing that, for any basis, the prescribed triangular pairings cost exactly $2^{-\binom t2}$. The base probability of a red clique is between $c_0 2^{-\binom t2}$ and $2^{-\binom t2}$ for $c_0=\prod_{i\ge1}(1-2^{-i})>0$.

Given a red clique, write $W_i$ for the span of its first $i$ vectors. The span of its last $l$ covectors is $W_{t-l}^{\perp}$, since they vanish on the first $t-l$ vectors and are independent by triangularity. Therefore the two conditioning requirements in the retained model have event
$$
\mathcal E=\{W_e\subseteq\ker w,\ d\in W_{t-l}\}.
$$
Under a uniform basis the first condition has probability $(2^{t-e}-1)/(2^t-1)$. Given $W_e$, if $d\notin W_e$ then the probability of the second is $(2^m-1)/(2^{t-e}-1)$, using the uniform $m$-subspace in the quotient by $W_e$. If $d\in W_e$ the second condition already holds. Conditional on $W_e\subseteq\ker w$, the latter case has probability zero if $w(d)=1$ and otherwise at most $2^{e-t+1}$. It follows that the probability of $\mathcal E$ conditional on red is always at most $O(2^{-e-l})$, and is also at least a constant times $2^{-e-l}$ when $m\ge1$. These bounds include $e=t$, where the first condition is impossible and only the upper bound applies.

Under the unconditioned base law, the probability of all the individual conditioning requirements is $(1+o(1))2^{-e-l}$. Each such requirement costs $(2^{t-1}-1)/(2^t-1)$, and the labels are independent. Dividing shows that the retained model's red probability is at most a constant times $2^{-\binom t2}$ for every composition and at least a constant times this quantity when $m\ge1$.

## Certificates for small overlaps

Call a red $t$-set certified when every list of one or two of its first vectors is independent together with $d$, and every list of one or two of its covectors is independent together with $w$. This costs a fraction $o(1)$ of the red sets with $m\ge10\log_2 k$, uniformly in their composition.

To verify the first condition, use the base law conditional on red and $\mathcal E$. In the uniform basis before requiring $\mathcal E$, the coordinates $\delta$ of $d$ and the evaluations $\omega$ of $w$ on the basis are uniform over pairs of nonzero vectors with $\omega\cdot\delta=w(d)$. This follows from transitivity of invertible linear maps on such vector–covector pairs with a prescribed pairing. The event $\mathcal E$ fixes the first $e$ entries of $\omega$ and the last $l$ entries of $\delta$ to zero. Given any allowed $\omega$, there are at least $2^{t-l-1}-1$ possible nonzero $\delta$, all equally likely. Only $O(t^2)$ have weight at most two. Since $t-l=e+m$, their probability is $o(1)$. Reversing the order and interchanging vectors with covectors exchanges $e,l$ and proves the other condition. Consequently, for compositions with $m\ge10\log_2 k$, the certification probability is bounded above and below by constant multiples of $2^{-\binom t2}$.

Consider a second proposed set sharing $j\in\{1,2\}$ labels with a certified set. Given these shared labels, the conditional certification probability of the second set is at most a constant times its unconditioned certification probability in the retained model. Indeed, the joint tuples of shared labels in which the first list augmented by $d$ and the covector list augmented by $w$ are independent form one orbit for each matrix of pairings under the invertible maps fixing $d,w$. To see transitivity, map the corresponding first-vector spans and extend while intertwining the maps to the coordinate space given by the independent covectors. Extend first on the kernels of those maps and then on lifts of the remaining image directions.

Every such orbit consistent with the retained laws at the shared positions has probability bounded below by an absolute constant. Under the base law, choose each first vector with its prescribed $w$-value, avoiding the span of $d$ and earlier chosen vectors. This costs a constant probability per vector, since at most four vectors are excluded by the span. Then choose each covector with its evaluations on the independent augmented first list prescribed, avoiding the span of $w$ and earlier covectors. Again the cost is bounded below by a constant per label. Conditioning on the retained requirements only increases the orbit mass, since the requirements are constant on the orbit. Certification is invariant under the maps fixing $d,w$. Its conditional probability at any fixed tuple in the orbit is therefore at most its unconditioned probability divided by the orbit mass, as claimed.

## Larger overlaps and the threshold

When $j\ge3$ labels are shared, compare each unshared label law to the base law. Each retained requirement has probability $1/2+O(2^{-t})$ when present, so the density factor is at most $(2+O(2^{-t}))^{t-j}$. Under the base law, condition on the shared labels of one certified clique and expose the unshared labels of the other in order. A new first vector must annihilate the later shared covectors, which are independent. For $f$ such covectors this costs at most $2^{-f}$ under uniform nonzero sampling. On histories admitting completion the first vectors are independent, and the new covector satisfies the diagonal and the preceding red constraints at cost $2^{-i+1}$ at position $i$. This gives the conditional bound
$$
(2+O(2^{-t}))^{t-j}2^{-\binom t2+\binom j2}.
$$
[Full-rank ordered completion](POLARITY_PIVOTAL_EDGES.md#a-full-rank-red-clique)

For $B>2$, condition on retention indicators with total eligible order $M=(1+o(1))N/4$, and with each of the three intervals having at least $N/(5k^4)$ eligible positions. This event has probability tending to one uniformly by binomial concentration. Restrict attention to the family of $t$-sets containing at least $\lceil 10\log_2 k\rceil$ positions from each interval. Its fraction among all $t$-sets is at least $\exp[-O(\log^2 k)]$. In an ordered sample one can prescribe that many draws from each region at the start, with conditional probability at least a fixed inverse power of $k$ per draw.

For two ordinary uniform $t$-sets put
$$
A_j=\binom tj\frac{(t)_j}{(M)_j}2^{\binom j2}.
$$
For $j=1,2$ the overlap probabilities tend to zero exponentially, even after conditioning the two sets into the prescribed family. For $3\le j\le t/4$, the bound $A_j\le[(t^2/M)2^{t/8}]^j$ shows that multiplying by $2^{t-j}$ still leaves an exponentially small sum. For $t/4<j\le t/2$, the estimate using $2^{t/4}$ instead gives $2^{-\Omega(t^2)}$, which absorbs the same factor. For $j>t/2$ put $h=t-j$. Then
$$
\frac{A_{t-h}}{A_t}\le[tM2^{-3t/4+1/2}]^h,qquad
A_t=\frac{2^{\binom t2}}{\binom Mt}=2^{-\Omega(t)},
$$
since $M/(t2^{t/2})\to B/(2e\sqrt2)>1/(e\sqrt2)$. The geometric ratio absorbs $2^h$, and the conditioning on the family costs at most $\exp[O(\log^2 k)]$ in these overlap bounds. [Near-full overlap calculation](POLARITY_LEADING_CONSTANT.md#an-overlap-estimate-at-the-leading-constant)

The certified count has mean at least a constant times the family size times $2^{-\binom t2}$. Disjoint candidates are independent, even when their individual probabilities differ. For nonzero overlaps the conditional bounds and the uniform upper bound on the individual probabilities give relative variance $2^{-\Omega(k)}$ by the preceding sums. The failure probability is $2^{-\Omega_B(k)}$ uniformly. Indeed a binomial tail gives exponentially stronger concentration than needed if we restrict the total to a fixed sufficiently small relative tolerance about $N/4$. The same proof permits omission of any deterministic $o(N)$ positions provided each interval still has at least $N/k^4$ unexposed positions. For $B<2$, the upper bound for a single clique, valid for all compositions, instead gives expected count at most $O(\binom Mt2^{-\binom t2})=o(1)$ at the concentrated eligible order. This proves the lower side.

Finally, the fraction of ordered pairs without the stated positional separation tends to zero. The fraction with repeated first vectors or covectors also tends to zero in probability by a first moment bound. The original blue density tends to $1/2$, since indicators on disjoint pairs use independent labels and each pair is blue with probability $1/2+O(2^{-p})$. The uniform one-pair estimates and Markov's inequality therefore give the asserted fraction among blue edges.

## Why every one-sided repair fails above twice the threshold

For $B>2$ the rooted upper-side estimate also holds for all blue pairs with repeated first coordinates or covectors. If $w=0$, the pre-root pool has base law on $H$ and retention $1/2+o(1)$. Impose a further nonzero artificial functional vanishing on its first vectors. This leaves the pre-root law and $1/4+o(1)$ retention used above. If $d=0$, impose the analogous nonzero vector annihilated by the post-root covectors. These filters only discard candidates satisfying the root adjacencies and preserve all projected pairings. All choices of pairing between the artificial and actual restrictions are covered.

Call a $k$-set spaced if the number of positions before its first vertex, after its last vertex and between consecutive vertices is at least $2\lceil N/k^4\rceil$. Conditional only on the full labels of a specified spaced blue $K_k$, outside labels remain independent. For any edge of the clique, discard the other $k-2$ vertices of the specified clique when seeking its red completion. Each of the three intervals still has at least $N/k^4$ available positions. The rooted estimate and a union bound over edges show that the conditional probability of any edge lacking a red completion is at most $k^2 2^{-\Omega_B(k)}$. The one-set blue probability is at most $2^{-\binom k2+O((\log k)^2)}$. Consequently the expected number of spaced blue cliques having any edge without a completion is at most $B^k2^{-\Omega_B(k)+o(k)}$. [One-set rank bound](POLARITY_LEADING_CONSTANT.md#original-blue-cliques)

We also need a lower bound on the *number* of spaced blue cliques. Use the [blue prefix and residual certificate construction](POLARITY_LEADING_CONSTANT.md#original-blue-cliques) with $d_*=\lceil\log_2 k\rceil+1$ pairs and $t_*=k-2d_*$. Insert gaps of $G=\lceil N/k^3\rceil$ before the first prefix bin, after each prefix bin, and after the main residual pool. The prefix and all gaps use $o(N)$ positions. With high probability the prefix succeeds. The eligible main pool has order $M_*=(1+o(1))N2^{-d_*}$, where relative errors may be taken to vanish with $k$. Conditional on its size and on the prefix, its positions form a uniform subset of the raw main pool, since qualification probabilities there are identical and independent. A uniform $t_*$-subset of this eligible pool is therefore marginally uniform among all $t_*$-sets of the raw main positions. Its probability of a gap smaller than $2G$ is $O(k^2G/N)=o(1)$. By Markov's inequality, with high probability a $1-o(1)$ fraction of the eligible candidate sets have at least $2G$ between successive vertices. Each such set joined to the prefix is spaced.

Now condition on the qualification indicators. The projected labels remain independent with the mixed-diagonal law in that construction. On the spaced candidate family, the certified count has conditional expectation at least
$$
(1-o(1))c_1\binom{M_*}{t_*}2^{-\binom{t_*}{2}}
    = B^k e^{o(k)}
$$
for a fixed $c_1>0$, using Stirling's formula, $t_*=k-O(\log k)$ and $k2^{k/2}2^{-d_*}=k2^{t_*/2}$. The earlier second-moment bound applies since $B>1$; conditioning two candidate sets to be spaced inflates the nonzero-overlap sum by at most $(1-o(1))^{-2}$. The conditional relative variance tends to zero. Distinct residual sets give distinct original blue cliques. Thus with high probability the total spaced blue count is at least $B^k e^{-o(k)}$.

Markov's inequality for the preceding exponentially smaller bad count leaves a spaced blue clique every edge of which has a completion. Its edges either all stay blue or one becomes red and completes a red $K_k$. This holds simultaneously for every choice of blue-to-red edits. In the other direction the [priority repair](POLARITY_SPARSE_REPAIR.md) succeeds for $B<\sqrt2$. The one-sided repair question in the range $\sqrt2\le B\le2$ remains open here.

The pivotal fraction also determines the limit under independent flips of probability $q$ when $B>2$ and $qN^2\to\lambda\in[0,\infty]$. The probability of a red $K_k$ tends to $1-\exp(-\lambda/4)$ by the [pivotal-edge count sandwich](POLARITY_PIVOTAL_EDGES.md#simultaneous-count-and-independent-recoloring). For $B<2$ and bounded $qN^2$ that probability tends to zero by the [pattern first moment](POLARITY_LEADING_CONSTANT.md#red-cliques-after-a-bounded-expected-number-of-recolorings).
