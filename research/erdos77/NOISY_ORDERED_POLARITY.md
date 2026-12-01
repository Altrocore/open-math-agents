# An obstruction to one-sided noise in ordered binary polarity samples

Fix $\varepsilon>0$. On an ordered set of $N\ge2^{(1/2+\varepsilon)k}$ vertices, choose labels independently in dimension $p\ge1$. The first vector $a$ is uniform among the nonzero vectors of $\mathbb F_2^p$. Given $a$, the functional $b$ is uniform subject to $b(a)=1$. For vertices $i<j$, color the edge red if $b_j(a_i)=0$ and blue if $b_j(a_i)=1$. Independently on each blue edge, change its color to red with probability $q$.

**Theorem.** The resulting coloring contains a monochromatic $K_k$ with probability tending to one, uniformly over the dimension $p$ and the noise probability $q\in[0,1]$. The order, dimension and noise parameter can be prescribed separately at each $k$. The conclusion concerns independent labels and independent one-sided noise at the given sample order. [Bradač's underlying ordered polarity graph](https://arxiv.org/html/2605.28793v3#S3)

All logarithms in the proof are base two. We may decrease $\varepsilon$ to assume $0<\varepsilon\le1/8$ and restrict to the first $\lceil 2^{(1/2+\varepsilon)k}\rceil$ vertices. Set
$$
\eta=\varepsilon/16,\qquad
B_0=\binom{\lceil2/\varepsilon\rceil+1}{2},\qquad
c=\frac{\varepsilon}{8B_0}.
$$
Call the noise small if $q<2^{-ck}$. Once we have found an original blue clique without using noise, its $\binom k2$ edges all survive with probability at least $1-\binom k2 2^{-ck}=1-o(1)$. For red constructions every original red edge is preserved.

## A residual clique calculation

We use either of two independent-label laws in $\mathbb F_2^P$. In both, the first vector $a$ is uniform nonzero. In the first law the second label $b$ satisfies $b(a)=1$ and is uniform subject to that constraint. In the other law it satisfies $b(a)=0$ and is uniform subject to that constraint. We seek $L$ vertices on which $b_j(a_i)=0$ for all $i<j$. Assume $P-L\ge\eta k$, $L\le k$, and that the residual pool size $U$ satisfies $\log U\ge L/2+\delta k$ for some fixed $\delta>0$.

Count only tuples whose two lists of vectors and functionals are each linearly independent. Call these tuples certified. For a fixed $L$-set, the first vectors are independent with probability at least $1-O(k2^{L-P})$ by sequential exposure. Once they are independent, the probability of all $\binom L2$ zero conditions is exactly $2^{-\binom L2}$. In the law with $b(a)=1$, the pairing matrix on a successful tuple is triangular with diagonal ones, so the functionals are automatically independent. In the law with $b(a)=0$, condition on the first vectors and on success. The functionals $b_i$ are independent, with $b_i$ uniform on the annihilator of $a_1,\dots,a_i$. Expose them in reverse order. The later functionals lie in that same annihilator, and the probability that $b_i$ belongs to their span is at most $2^{L-i}/2^{P-i}=2^{L-P}$. Thus in either law the probability of a certified tuple is $(1-o(1))2^{-\binom L2}$.

For the second moment, fix the full labels of one certified $L$-set and consider certification on a second set sharing $j$ vertices. Expose its new vertices in order. For one new vertex, let $f$ be the number of later shared vertices and let $d$ be the number of earlier vertices in the second set. The new first vector must be orthogonal to the $f$ later shared functionals. These are linearly independent by certification of the first set. Uniform sampling from the nonzero vectors costs at most $2^{-f}/(1-2^{-P})$ in conditional probability. To certify the second set, its earlier first vectors must be independent and the new vector must lie outside their span. For any such new vector the $d$ constraints on its sampled functional are independent of its diagonal constraint and cost exactly $2^{-d}$. Every required edge with at least one new endpoint is counted once in these two costs. An edge between two shared vertices already meets the condition. This bounds the joint probability divided by the product of the marginals by
$$
(1+o(1))\,2^{\binom j2}.
$$
The error is uniform since there are at most $k$ new vertices and the first-set certification probability after normalization tends to one. For disjoint sets the ratio is exactly one.

For two uniform $L$-sets, their intersection $J$ satisfies $\Pr(J\ge j)\le(L^2/U)^j$ by a union bound over subsets of the first set. Hence the nonzero-overlap contribution is at most
$$
(1+o(1))\sum_{j=1}^L \left[(L^2/U)2^{(L-1)/2}\right]^j=o(1).
$$
The variance divided by the square of the mean therefore tends to zero. This proves that the residual pool contains the required clique with high probability. The same overlap calculation for ordinary independent fair edges gives a clique of size $k$ in any fair graph on at least $2^{(1/2+\delta)k}$ vertices. By monotone coupling this also holds for any larger edge probability.

## Small and intermediate dimensions

If $p\le\varepsilon k/2$, choose a fixed nonzero first vector. By a binomial concentration bound its cell has order at least $2^{(1/2+\varepsilon/3)k}$ with high probability. All edges in this cell are originally blue, since every second label reads one on the common first vector. After noise they are independent and one of the two colors has probability at least $1/2$. The ordinary fair-edge clique estimate just proved applies to that color.

Next suppose $\varepsilon k/2<p\le(1/2+2\eta)k$. With small noise a fixed first-vector cell has exponentially many vertices with high probability. Select $k$ of them from the labels and apply the blue survival bound.

For larger noise, fix a basis $e_1,\ldots,e_p$ and let $W_i$ be the span of the first $i$ basis vectors. Reserve $p$ disjoint consecutive blocks of order $\lfloor N/p\rfloor$. In block $i$ retain vertices satisfying
$$
a\in e_i+W_{i-1},\qquad b|_{W_{i-1}}=0 .
$$
Their probability is $1/(2^p-1)$, since the first condition gives $2^{i-1}$ equally likely choices and the second costs $2^{-(i-1)}$ given each of those choices. Edges between retained vertices in distinct blocks are originally red. Edges within a retained cell are originally blue, because its functionals read one on the entire coset $e_i+W_{i-1}$. With high probability each block has at least $2^{(\varepsilon-2\eta-o(1))k}$ retained vertices. Within each take disjoint groups of size $\lceil k/p\rceil\le\lceil2/\varepsilon\rceil+1$. Each group becomes a red clique with probability at least $q^{B_0}\ge2^{-cB_0k}$, and the trials in disjoint groups are independent. Since $cB_0=\varepsilon/8<\varepsilon-2\eta$, all $p$ blocks have such a group with high probability. They combine to a red clique of size at least $k$.

## Large dimensions and the birthday step

Suppose $p>(1/2+2\eta)k$. Reserve consecutive disjoint blocks of size at least $\lfloor N/(2k+2)\rfloor$, with one block for each selection step and one for the residual pool. For noise $q\ge2^{-ck}$ construct a red clique. For small noise construct an original blue clique before revealing the noise. In the blue construction fix a nonzero functional $z$, retain only first labels with $z(a)=1$, and write $u=b+z$. Given $a$, $u$ is uniform subject to $u(a)=0$. For this restricted sample the original blue condition between earlier $i$ and later $j$ is $u_j(a_i)=0$.

First suppose $p<\lceil(1+\eta)k\rceil$, and put
$$
d=\lceil(1+\eta)k\rceil-p,qquad L=k-2d,qquad P=p-d.
$$
There will be $d$ steps selecting pairs. These parameters obey $L\ge2\eta k-O(1)$ and $P-L\ge\eta k$. After $r$ pair steps let $W$ be the span of the first vectors selected so far. Its dimension is $r$. In the next block require $a\notin W$ and, for red, $b|_W=0$. For blue require $z(a)=1$ and $u|_W=0$. Given a first vector outside $W$, the annihilation condition costs exactly $2^{-r}$ in both cases because the constraints on $W$ are independent of the diagonal constraint.

For red, the proportion meeting the first-vector condition is at least $1/2$. For blue it is at least $1/4$: at $r=0$ at least half the nonzero vectors satisfy $z(a)=1$, and after the first step $W$ contains a vector reading one under $z$. In the latter case exactly half of each coset of $W$ satisfies $z(a)=1$. In either construction a binomial estimate gives at least $U_r\ge N2^{-r}/O(k)$ retained labels with high probability. Conditional on which labels are retained, their projected first vectors are independent uniform nonzero vectors in the quotient, except at the first blue step where they are uniform on $z(a)=1$. In all cases their support size is at most $2^{p-r}$.

Take a pair with equal projected first vectors. For red the pair's internal edge is originally blue because the later functional reads one on its own first vector and vanishes on $W$. Require the noise to change this edge to red. For blue the internal edge is already blue, since the later $u$ reads zero on both vectors. In either case all edges to previously chosen pairs have the required original color by the annihilation condition. Adjoining the two first vectors increases the span dimension by exactly one, since they belong to the same nonzero coset of $W$.

For a pool of $U_r$ eligible vertices and projection support size $Q\le2^{p-r}$, the number of successful pairs has mean $\binom{U_r}{2}/Q$ for blue and $q\binom{U_r}{2}/Q$ for red. Pair indicators are pairwise independent even when two pairs share one vertex: for independent uniform projections the two equality constraints then have joint probability $Q^{-2}$. In the red case the additional noise variables are independent of these constraints and of each other. Conditional on the earlier blocks, the mean is at least
$$
2^{2\log N-p-r-ck-O(\log k)}
\ge2^{(2\varepsilon-\eta-c-o(1))k}
$$
at every step with the stated pool size, since $p+r\le p+d\le(1+\eta)k+1$. The variance is at most the mean. Its reciprocal bounds the probability that no pair succeeds. A union bound over the at most $k$ steps completes the prefix construction with probability $1-o(1)$.

In the residual block use the same filter with the final span $W$ of dimension $d$. The quotient law is exactly the one in the residual clique calculation, with diagonal one for red and zero for blue. For blue this uses $d\ge1$, so every quotient coset has equally many lifts with $z(a)=1$. The combined first conditions and annihilation constraints leave the second label uniform subject to the indicated diagonal constraint on the quotient. The filtered order obeys
$$
\log U\ge\log N-d-O(\log k)\ge L/2+\varepsilon k-O(\log k).
$$
It therefore supplies the remaining $L$ vertices. The $2d$ prefix vertices already have the required edges to all such residual vertices.

Finally suppose $p\ge\lceil(1+\eta)k\rceil$. For red, apply the residual lemma directly with $P=p$ and $L=k$. For blue, first reserve one vertex with $z(a)=1$ in the first block, which exists with high probability. Use its first-vector span as $W$ to filter the next block. The quotient has $P=p-1$, the requested clique size is $L=k-1$, and $P-L\ge\eta k$. Losing a fixed factor and the polynomial block factor in pool size still leaves $\log U\ge L/2+\varepsilon k-O(\log k)$. The anchor and the residual clique give $k$ original blue vertices. In both blue cases, applying the independent noise survival bound completes the proof.
