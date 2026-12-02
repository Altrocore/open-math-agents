# Leading constants for blue cliques and one-sided polarity edits

Fix $p=k-1$ and write $H=2^{k/2}$ and $\alpha_0=1/(e\sqrt2)$. In the ordered binary polarity model, each label $(a_i,b_i)$ is independent and uniform subject to $a_i\ne0$ and $b_i(a_i)=1$ in dimension $p$. For $i<j$, the edge is blue when $b_j(a_i)=1$ and red otherwise. The original graph has no red $K_k$, by the rank of the triangular pairing matrix of a red clique. [Bradač's ordered model, Section 3](https://arxiv.org/html/2605.28793v3#S3)

**Threshold for original blue cliques.** For $N=(c+o(1))kH$ with fixed $c>0$, the probability of an original blue $K_k$ tends to zero if $c<\alpha_0$ and to one if $c>\alpha_0$.

**Adaptive recoloring window.** At the same orders, if $c<\alpha_0$ then, with probability tending to one, zero edits suffice for diagonal avoidance. If $c>3\alpha_0$, then, with probability tending to one, every choice of blue edges to recolor red leaves a monochromatic $K_k$. The later [priority repair](POLARITY_SPARSE_REPAIR.md) succeeds for $c<\sqrt2\,\alpha_0$, and the [common-neighborhood proof](POLARITY_ROOTED_THRESHOLD.md) gives failure for $c>2\alpha_0$. [Polynomial-order obstruction](POLARITY_CRITICAL_ORDER.md)

## An overlap estimate at the leading constant

Suppose $t\to\infty$ and $m=(c+o(1))t2^{t/2}$ for a fixed $c>\alpha_0$. For two uniform $t$-sets among $m$ positions, bound the probability of overlap at least $j$ by $\binom tj(t)_j/(m)_j$, where $(u)_j$ is the falling factorial. Define
$$
A_j=\binom tj\frac{(t)_j}{(m)_j}2^{\binom j2}.
$$
Then $\sum_{j=1}^t A_j=2^{-\Omega(t)}$. For $j\le t/2$ the terms are at most $[(t^2/m)2^{t/4}]^j$ and form a geometrically bounded sum. At the other end, $A_t=2^{\binom t2}/\binom mt=2^{-\Omega(t)}$ by Stirling, since $ce\sqrt2>1$. For $j=t-h>t/2$, the exact ratio is
$$
\frac{A_{t-h}}{A_t}
=\binom th\frac{(m-t+h)_h}{h!}\,2^{-th+h(h+1)/2}
\le [tm\,2^{-3t/4+1/2}]^h .
$$
The base tends to zero. This gives the exponential bound including intersections close to the full set.

## Original blue cliques

For the lower side of the threshold, expose a candidate $k$-set in order. If the first-vector rank is $r$, a rank increase satisfying all blue constraints has conditional probability at most $2^{-r}$. On a successful nonempty prefix there is a linear functional on the span taking value one on each first vector. It is unique because the vectors span. To preserve the rank the new vector must take value one under that functional, giving $2^{r-1}$ choices. The new covector must agree with the functional on the span, an event of probability $2^{1-r}$ conditional on the new vector. The rank-preserving step thus has probability $(2^p-1)^{-1}$. A rank schedule with $h$ rank-preserving steps has probability at most
$$
(1-2^{-p})^{-h}2^{-\binom{k-h}{2}-ph}
=(1-2^{-p})^{-h}2^{-\binom k2-\binom h2}.
$$
Summing over schedules, using $\binom kh\le k^h$, bounds the one-set probability by $2^{-\binom k2+O((\log k)^2)}$. The expected number of blue $K_k$ is therefore at most $(ce\sqrt2+o(1))^k2^{O((\log k)^2)}$, which tends to zero for $c<\alpha_0$.

For the upper side, let $d=\lceil\log_2 k\rceil+1$ and $t=k-2d$. Use $2d$ ordered prefix bins of width $\lfloor k^{3/4}H\rfloor$. This costs $o(kH)$ positions. Fix $z\ne0$ in the dual space. After choosing $r$ pairs, let $W$ be the $r$-dimensional span of their first vectors. In each of the next two bins keep labels with $z(a)=1$, $a\notin W$ and $b|_W=z|_W$. The qualification probability is at least $2^{-r}/4$. The projected vectors of the qualifying labels are uniform on a common support of size at most $2^{p-r}$. For $r=0$ this is the affine slice $z(a)=1$. For $r>0$, every coset of $W$ has equally many lifts with $z(a)=1$. Binomial concentration supplies $\Omega(k^{3/4}H2^{-r})$ eligible labels in each bin. The number of equal-projection pairs across the bins has mean $\Omega(k^{3/2}2^{-r})=\Omega(k^{1/2})$ and variance at most the mean, by pairwise independence. A matched pair is blue internally, sees all earlier chosen vertices in blue, and adds one dimension to $W$. Summing the failure probabilities over $d=O(\log k)$ steps gives the blue prefix with probability tending to one. [Birthday pairing and quotient law](NOISY_ORDERED_POLARITY.md#large-dimensions-and-the-birthday-step)

In the residual pool keep $a\notin W$ and $b|_W=z|_W$. Each label qualifies with probability
$$
2^{-d}\frac{2^p-2^d}{2^p-1}.
$$
Given qualification, its projection $a'$ to $V/W$ is uniform nonzero and $e=1+z(a)$ is a fair bit independent of $a'$. Indeed $z|_W\ne0$, so half the lifts in each coset give each bit, and the qualification probability given $a\notin W$ is the same for all such lifts. The covector $u=b+z$ descends to the quotient and is uniform subject to $u(a')=e$. The dimension is $P=p-d$, and the blue condition between residual vertices $i<j$ is $u_j(a_i')=e_i$. All residual vertices see the prefix in blue. The descended functional, color equivalence, and equal counts of the two types of lifts have [Lean proofs](PolarityQuotient.lean).

For a prescribed residual $t$-set, call it certified if it is blue and both lists of projected vectors and covectors are independent. The first vectors are independent with probability at least $c_0=\prod_{i\ge1}(1-2^{-i})>0$. Conditional on independent first vectors and the bits, the forward constraints cost $2^{-\binom t2}$. Each $u_j$ is then uniform on an affine space of dimension $P-j$. Reveal the covectors in reverse order. At position $j$ the span of the $t-j$ later covectors meets the affine space in at most $2^{t-j}$ points, so the chance of independence is at least $(1-2^{t-P})^t$. Here $P-t=d-1\ge\log_2 k$, so this factor stays bounded away from zero. Thus the certification probability is at least a constant times $2^{-\binom t2}$.

Given the labels of one certified $t$-set, expose the unshared labels of a second proposed $t$-set in order. A new first vector must give $f$ prescribed evaluations against the $f$ later shared covectors. They are independent. Given the new bit $e$, the probability is at most $2^{-f}/(1-2^{-P})$ under uniform nonzero sampling. On histories allowing certification, the new covector must meet the $j-1$ evaluations on its preceding independent first vectors in addition to its own diagonal. This costs $2^{-(j-1)}$. Thus sharing $s$ labels gives conditional completion probability at most $(1+o(1))2^{-\binom t2+\binom s2}$, since $k2^{-P}=o(1)$. Disjoint candidate sets give independent events.

When $c>\alpha_0$, the filtered order is $(c+o(1))kH2^{-d}=(c+o(1))t2^{t/2}$ with probability tending to one. Conditional on the qualification indicators, use any fixed $\lfloor c' t2^{t/2}\rfloor$ qualifying positions, for a constant $\alpha_0<c'<c$. The overlap estimate bounds the relative variance of their certified count by $2^{-\Omega(t)}$. A blue residual clique therefore exists with high probability and joins the prefix.

## Dimensions near the diagonal

The original blue-clique threshold has the same leading constant along every dimension sequence with $D_+=\max(0,k-p)=o(\sqrt k)$. This also gives the original monochromatic threshold there. When $p\ge k$, a fixed set is red with probability at most $2^{-\binom k2}$ by triangularity, so red cliques also vanish below the threshold.

For avoidance, the rank-schedule identity in dimension $p$ has an additional factor $2^{(k-1-p)h}$ relative to $p=k-1$. The schedule sum is at most $2^{O((D_++\log k)^2)}=2^{o(k)}$ after removing the fair-edge factor. Thus the same first moment proves the lower side. The diagonal lower-side count follows Bradač's rank argument. [Bradač, Lemma 3.1](https://arxiv.org/html/2605.28793v3#S3)

For occurrence set $d=\max(0,k-p+\lceil\log_2 k\rceil+1)$. If $d=0$, the same certification proof applies directly with $t=k$, $P=p$, all bits $e_i=1$, and $u_i=b_i$. Otherwise use $d$ birthday steps. At rank $r<d$ take two bins of width
$$
\left\lceil 2^{(p+r)/2} k^{1/4} 2^{(d-r)/4}\right\rceil .
$$
Their total width is $O(2^{(p+d)/2} k^{1/4}+d)=O(k^{3/4}H)=o(kH)$ by a geometric sum. The expected qualifying count in each bin grows exponentially, since $p-r\sim k$. After concentration, the match count has mean at least a constant times $k^{1/2}2^{(d-r)/2}$. The sum of the inverse means across all steps is $O(k^{-1/2})$, giving the whole prefix with high probability. In the residual argument $t=k-2d\sim k$, $P=p-d$, and $P-t\ge\log_2 k$, so the qualification fraction and the overlap calculation give the same threshold. The finite mixed-diagonal quotient law and its color rule are also [checked by enumeration](verify_polarity.py).

## Certifying a blue clique when $c>3\alpha_0$

Choose fixed $c_B>\alpha_0$ and $c_R>2\alpha_0$ with $c_B+c_R<c$. Reserve $\lfloor k^{3/4}H\rfloor$ positions before the prefix and $\lfloor c_RkH\rfloor$ positions after the blue-clique search. Use the same prefix construction with a reserved gap of width $g=\lfloor H/k^{1/2}\rfloor$ after each prefix bin. After the prefix, use an active pool of $(c_B+o(1))kH$ positions in consecutive blocks of width $\lfloor H/k^{1/4}\rfloor$, separated by unused gaps of width $g$. The gaps cost $o(kH)$ positions. The blue-clique search uses no reservoir or gap labels.

In the filtered active pool, each active block has at most $O(k^{-5/4})$ of the qualifying positions with high probability. This follows by binomial concentration of its eligible count around the common qualification probability times its length. There are only polynomially many blocks and even the smallest allowed full block has exponentially many eligible positions in expectation. Discard a final incomplete block if necessary. A uniform $t$-set among the eligible positions chooses at most one from each block with probability at least $\exp[-O(k^{3/4})]$. In a sequential draw, at step $i$ the mass of the $i-1$ forbidden blocks is at most $O(ik^{-5/4})$, which gives the stated product bound. Conditioning two candidate sets to meet this spacing requirement multiplies the nonzero-overlap bound by at most $\exp[O(k^{3/4})]$. This preserves the exponentially small relative variance. Thus the selected original blue clique uses distinct active blocks and distinct prefix bins.

For an edge $xy$ of that clique with $a_x\ne a_y$, use the pre-reservoir and the gap just after the block containing $x$. The gap lies before $y$. Conditional on all search labels, these two pools are independent of the selected clique. The four-anchor construction finds $u$ in the pre-reservoir and $v$ in the gap, so that $u,x,v,y$ have rank three and only $xy$ is blue. Its per-pair success probability is of order $2^{-p}$. Splitting both pools into $\lceil20\log_2 k\rceil$ pieces gives independent trials whose mean count is $\Omega(k^{1/4}/(\log k)^2)$. As in the four-anchor proof, the variance divided by mean squared is at most the inverse mean plus $O(1/L_1+1/L_2)$ for piece sizes $L_1,L_2$. Each trial succeeds with probability at least $1/2$ for large $k$, and a union bound over the clique's edges gives a configuration for each. For $a_x=a_y$, use the endpoints alone, of rank one. [Four-anchor and repeated-label completions](POLARITY_PIVOTAL_EDGES.md)

All anchor choices leave the post-reservoir untouched. For rank three, filtering by annihilation of the anchor span retains a fraction $1/8+o(1)$ and gives the ordinary unit-diagonal label law in dimension $k-4$. The desired clique size is $t'=k-4$, and the filtered order divided by $t'2^{t'/2}$ tends to $c_R/2>\alpha_0$. For rank one the fraction is $1/2+o(1)$ and the corresponding ratio for $t'=k-2$ tends to $c_R>\alpha_0$. The full-rank red witness probability is at least $c_0 2^{-\binom{t'}2}$. Its overlap bound is the same as above, so the conditional failure probability per edge is $2^{-\Omega(k)}$. A union bound gives a pivotal completion for every edge of the chosen blue clique. [Full-rank red witnesses](POLARITY_PIVOTAL_EDGES.md#a-full-rank-red-clique)

If all edges of the chosen clique stay blue, it survives. If any edge is recolored, its completion becomes a red $K_k$ and survives all further blue-to-red edits.

## Red cliques after a bounded expected number of recolorings

Let $N=(c+o(1))kH$, $p=k-1$, and recolor each blue edge red independently with probability $q$. If $c<2\alpha_0$ and $qN^2=O(1)$, then the probability of a red $K_k$ tends to zero. This includes the interval $\alpha_0<c<2\alpha_0$, where an original blue $K_k$ already exists with high probability.

Indeed, the less specialized [rank-schedule upper bound](POLARITY_CRITICAL_ORDER.md#avoidance-below-the-critical-order) works for any prescribed pattern on a $k$-set. Requiring prescribed values on a basis costs at most $2^{-r}$ on a rank increase and at most $2^{1-r}$ conditional on a dependent first vector. Inconsistent equations only reduce these bounds. Each pattern therefore has probability at most $2^{-m+O((\log k)^2)}$ for $m=\binom k2$, uniformly in the pattern. The all-red pattern has probability zero. To become red, an original pattern with $h$ blue edges needs all $h$ independent flips. The expected red-clique count after recoloring is at most
$$
\binom Nk 2^{-m+O((\log k)^2)}\big[(1+q)^m-1\big]
\le (c/\alpha_0)^k 2^{o(k)} O(k^2/N^2).
$$
Because $N^2=2^{k+o(k)}$, this tends to zero for the claimed range. Counting the patterns with one blue edge also shows that the expected proportion of red-pivotal edges tends to zero there.

At the other end, take fixed $c>6\alpha_0$ and $qN^2\to\lambda\in[0,\infty]$. The probability of a red $K_k$ tends to $1-\exp(-\lambda/4)$. In the [three-interval proof](POLARITY_CRITICAL_ORDER.md#typical-pivotal-edges-at-the-critical-order), the largest interval has at least $(N-2)/3$ positions. For the middle quotient the retained fraction is $1/4+o(1)$ and the clique size is $k-2$. For the outer interval it is $1/8+o(1)$ and the clique size is $k-4$. In both cases the filtered order divided by $t2^{t/2}$ is at least $c/6-o(1)$ for the relevant $t$. Using the sharp ordinary-set overlap bound above supplies the required full-rank red clique with probability tending to one. The argument there counts almost all blue edges as pivotal and yields the stated limit.
