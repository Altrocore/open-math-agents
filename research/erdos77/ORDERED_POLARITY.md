# Ordered binary polarity graphs near the diagonal

Bradač's ordered construction gives the following lower bound as $s,k\to\infty$ with $s\le k$. Write $p=s-1$ and $D=k-p$. An exact count followed by vertex deletion gives

$$
 R(s,k)\ \ge\ (1-o(1))\frac{k}{e}
 \binom{k-1}{D}^{-1/(k-1)}
 2^{\,k/2-D(D-1)/(2(k-1))}.                                                   \tag{1}
$$

For fixed $g=k-s\ge 0$ this is $(1-o(1))(k/e)2^{k/2}$. For $g\ge3$ fixed it improves the near-diagonal Spencer expression in Bradač's equation (5) by the limiting factor $2^{(g-2)/4}$. On the diagonal, Spencer's lower bound still has a larger prefactor by $\sqrt2$. We also prove a first-moment obstruction that allows arbitrary first-coordinate labels and ordering, and any homogeneous independent random recoloring of the edges. A separate deterministic proof bounds the order by $(k-1)2^{1+\lceil k/2\rceil}$ when $p=k-1$ and $b_i=Aa_i$ for any fixed matrix $A$. [Bradač, Section 3 and Appendix A](https://arxiv.org/html/2605.28793v3#S3) · [Spencer's diagonal lower bound](https://www.sciencedirect.com/science/article/pii/0097316575900710)

## The exact uniform count

Use ordered vertices with labels $(a_i,b_i)\in(\mathbb F_2^p)^2$ satisfying $a_i\cdot b_i=1$. Color $ij$, $i<j$, red if $a_i\cdot b_j=0$, and blue otherwise. On a red clique of size $m$, the matrix $(a_i\cdot b_j)$ in order is lower triangular with unit diagonal. Its rank is $m\le p$. Repeated labels on different vertices are allowed. Choose each label independently and uniformly from the $(2^p-1)2^{p-1}$ admissible pairs. Indeed each nonzero $a$ has exactly $2^{p-1}$ admissible $b$'s. [Bradač's directed model and forward tuples](https://arxiv.org/html/2605.28793v3#S3.L1)

Write $P_{k,p}$ for the probability of a blue $k$-clique on prescribed positions and $m=\binom k2$. Given a valid prefix of pairs, let $r$ be the dimension of the span of its first-coordinate vectors. A linear functional taking the value one on every such vector exists and is unique on their span, by the constraint on the last second-coordinate vector. At positive rank, a step preserving the rank has exactly $2^{r-1}$ choices for the new first coordinate and $2^{p-r}$ choices for its second coordinate. A step increasing the rank from $r$ to $r+1$ has $(2^p-2^r)2^{p-r-1}$ choices. The first step increases the rank. These counts include the condition on the new diagonal entry.

Hence the number of successful label assignments with final rank $r$ is

$$
 \binom{k-1}{r-1}2^{(p-1)(k-r)}
 \prod_{i=0}^{r-1}(2^p-2^i)2^{p-i-1}.
$$

There are $r-1$ rank increases among the last $k-1$ positions. The factor for a rank-preserving step is independent of its position. Summing over $1\le r\le p$, dividing by $[(2^p-1)2^{p-1}]^k$, and setting $j=p-r$ gives

$$
 P_{k,p}=2^{-m+\binom D2}(1-2^{-p})^{-k}
 \sum_{j=0}^{p-1}\binom{k-1}{D+j}2^{-\binom{j+1}{2}}
                  \prod_{i=j+1}^{p}(1-2^{-i}).                              \tag{2}
$$

The $j=0$ summand is at least $c\binom{k-1}{D}$ for $c=\prod_{i\ge1}(1-2^{-i})>0$. The entire sum is at most

$$
 \binom{k-1}{D}\sum_{j=0}^{p-1}k^j2^{-j(j+1)/2}
 \le \binom{k-1}{D}\,2^{O((\log k)^2)}.
$$

Maximizing the quadratic exponent and allowing $k$ terms gives the last inequality. Since $p\to\infty$, taking $(k-1)$st roots removes both this error and the normalization $(1-2^{-p})^{-k}$ up to factors tending to one.

There is additional structure on the diagonal. For $p=k-1$ and $L=\log_2 k$,

$$
 \log_2(P_{k,k-1}2^m)=\tfrac12 L^2-L\log_2 L+O(L).
$$

Indeed, with $u=j+1$ the summands up to factors in $[c,1]$ are $\binom{k-1}{u}2^{-\binom u2}$. For $L/2\le u\le2L$ their logarithms are at most $u(L-\log_2 L+O(1))-u^2/2$ by $\binom{k-1}{u}\le (ek/u)^u$. Outside this range the weaker bound $uL-u(u-1)/2$ is at most $3L^2/8+O(L)$. Summing costs at most $L$ further bits. Taking $u=\lfloor L-\log_2 L\rfloor$ and using $\binom{k-1}{u}\ge((k-1)/u)^u$ gives the matching lower estimate. Uniform binary polarity therefore has more blue diagonal cliques than fair independent edges by a superpolynomial factor, while the logarithm of that factor is $o(k)$.

## Vertex deletion

On $n$ ordered vertices, the expectation of the number of blue $k$-cliques is $\binom nkP_{k,p}$. In each realization remove at most one vertex per blue clique. The red clique bound survives. Choose

$$
 n=\left\lfloor \left(\frac{(k-1)!}{P_{k,p}}\right)^{1/(k-1)}\right\rfloor.
$$

Then $\binom nkP_{k,p}\le n^kP_{k,p}/k!\le n/k$. Some realization thus retains at least $(1-1/k)n$ vertices. Substituting (2) and Stirling's formula gives (1). Bradač's proof of Theorem 1.5 chooses its thinning parameter to leave an expected loss of at most one vertex. Here the allowable expected loss grows as $n/k$.

For every sublinear gap $g=k-s=o(k)$, the binomial factor in (1) tends to one and $D(D-1)/(2(k-1))=g^2/(2k)+o(1)$. For every fixed ratio $k/s\to C>1$, (1) gives a lower bound of order $k\,2^{s-s^2/(2k)}$. In fact the binomial factor is bounded below by $1/2$ and replacing the correction by $g^2/(2k)$ costs only a bounded factor. This refines the displayed fixed-ratio exponential bound in Bradač's Theorem 1.4. These comparisons concern the stated lower bounds. [Bradač's Theorems 1.4 and 1.5](https://arxiv.org/html/2605.28793v3#S1)

## Arbitrary first-coordinate choices and edge noise

Fix $N$ nonzero vectors $a_i\in\mathbb F_2^p$, allowing repetitions. Choose the order using any information about these vectors. Independently for each position choose $b_i$ uniformly subject to $a_i\cdot b_i=1$. For each forward edge allow an additional independent random channel with output-red probabilities $r_0,r_1$ when its dot product equals $0,1$ respectively. The channel is common to all edges and may vary with $k$. An order chosen with independent extra randomness is covered by conditioning on that randomness.

Without the extra channel, the expected number of blue $k$-cliques is at least

$$
 \binom{\lceil N/2\rceil}{k}2^{-m}.                                          \tag{3}
$$

A uniform covector $z$ satisfies $a_i\cdot z=1$ with probability $1/2$ for each $i$. Some $z$ thus takes the value one on at least half the indices. On any ordered $k$-tuple of indices from this half, all the constraints on $b_j$ are consistent, with $z$ a witness. If the first $j$ vectors have rank $d_j$, the conditional probability that $b_j$ gives all required ones is $2^{1-d_j}\ge 2^{1-j}$. Multiplying proves (3).

For the general channel, suppose $k\to\infty$ and $N\ge 2^{\kappa k}$ for some fixed $\kappa>0$. Let $P_{\rm mono}$ be the probability that a uniform $k$-subset is monochromatic in the output, also averaging over the $b_i$ and edge trials. For all such choices of dimensions, vectors, orders and channels,

$$
 \liminf_{k\to\infty} P_{\rm mono}^{1/m}\ \ge\ \tfrac12.                    \tag{4}
$$

First consider a target color whose conditional probabilities $v_0,v_1$ satisfy $v_1\ge v_0$ and put $\mu=(v_0+v_1)/2$. Use the half of the host from (3) and translate every $b_i$ there by $z$. The translated vectors $b'_i$ are independent uniform vectors in the linear kernels $a_i^\perp$. Each edge in the half has conditional target probability $\mu+(v_1-v_0)(-1)^{a_i\cdot b'_j}/2$ in the original order $i<j$. For any collection of edges the expectation of the product of their signs is nonnegative. Group the factors by their larger endpoint $j$. Each group is a character averaged over the linear space $a_j^\perp$, which gives zero or one, and the groups are independent. Expanding the edge-probability product, its constant term is $\mu^m$. All the other terms have nonnegative expectation. The fraction of $k$-subsets inside this half is at least $\exp[-O(k)]$. This proves a lower bound of $\mu-o(1)$ after taking $m$th roots, even when $v_0=0$.

Now suppose the target color favors dot zero, so $v_0\ge v_1$, with $v_1$ bounded below by a positive constant. If any one $a$ value occurs on at least a $2^{-k^{2/3}}$ fraction of the vertices, the fraction of $k$-subsets in that fiber is at least $\exp[-O(k^{5/3})]$. Within the fiber every original dot is one. Choosing whichever output color has probability at least $1/2$ on such edges already gives (4).

Otherwise let $w_a$ denote the frequency of value $a$, so $\max_a w_a<2^{-k^{2/3}}$. Take $\ell=\lfloor k^{1/3}\rfloor$ independent uniform covectors $z_1,\ldots,z_\ell$. For each nonzero $a$, its signature $(a\cdot z_j)_{j=1}^\ell$ is uniform in $\mathbb F_2^\ell$. Distinct nonzero $a,a'$ have independent signatures, since they are linearly independent over $\mathbb F_2$. For any one of the $\ell$ unit-vector signatures, the mass of its class has expectation $2^{-\ell}$ and variance at most $2^{-\ell}\sum_a w_a^2\le 2^{-\ell}\max_a w_a$. By Chebyshev and a union bound, some choice of covectors makes all $\ell$ classes have mass at least $2^{-\ell-1}$.

A uniform $k$-subset has probability at least $2^{-(\ell+2)k}$ of having balanced counts in these classes, with counts differing by at most one and summing to $k$. For this lower bound draw indices without replacement and prescribe one sequence of classes realizing these counts. Every class contains at least $2^{-\ell-1}N\gg k$ indices. The resulting vertices are then read in their original order. If position $j$ is in class $g$, translate $b_j$ by $z_g$. This again gives a uniform vector $b'_j\in a_j^\perp$. Between distinct classes the translation leaves the original dot unchanged. On these pairs the target probabilities are $\mu+(v_0-v_1)(-1)^{a_i\cdot b'_j}/2$. Bound each of the $B=O(k^2/\ell+k)$ within-class factors from below by $v_1$. The same character expansion on the remaining pairs gives conditional monochromatic probability at least $v_1^B\mu^{m-B}$. The cost of selecting the classes is $\exp[-o(k^2)]$, and $B=o(k^2)$, so the $m$th root is at least $\mu-o(1)$.

To finish, pass along any subsequence to convergent channel parameters and fix a target color whose limiting mean across the two dots is at least $1/2$. Pass further to fix the direction of its bias. The preceding arguments apply if it favors dot one, or if it favors dot zero with its smaller probability bounded below. The remaining limiting parameters for that target are $(v_0,v_1)=(1,0)$, since its limiting mean is at least $1/2$. The other color then favors dot one and has mean tending to $1/2$, so the first argument applies. This proves (4).

For $N\ge(\sqrt2+\delta)^k$, (4) implies that the expected number $\binom NkP_{\rm mono}$ exceeds $N$ for all sufficiently large $k$. Thus subtracting this expected count from $N$ cannot certify a surviving order with exponential base above $\sqrt2$. Exceptional samples, deletions that exploit overlaps between cliques and general joint designs of both coordinate families remain open in this approach. The existence and value of the diagonal Ramsey root limit remain open. [Erdős problem 77](https://www.erdosproblems.com/77)

## Deterministic obstruction for all joint linear labels

Let $b_i=Aa_i$ for an arbitrary binary $p\times p$ matrix $A$. For every ordering and every multiset of admissible labels, the vertices can be partitioned into at most
$$
 2^{1+p-\lfloor(p-1)/2\rfloor}
$$
blue cliques. With $p=k-1$, the absence of a blue $K_k$ therefore forces $N\le (k-1)2^{1+\lceil k/2\rceil}$. This upper bound applies to every individual realization, including any subset chosen after seeing the labels.

### A subspace lemma for arbitrary binary bilinear forms

Let $B$ be a bilinear form on $V=\mathbb F_2^p$, with $p\ge1$. There is a subspace $L$ of dimension at least $d=\lfloor(p-1)/2\rfloor$ such that $B(u,v)=0$ for all $u,v\in L$. Both orders of the arguments matter.

We prove this by induction on $p$. For $p\le 2$ take $L=0$. If $B$ is singular, take a nonzero vector $v$ in the right radical. Then $v$ belongs to $H=\{x:B(v,x)=0\}$ and annihilates $H$ on both sides. The form descends to $H/\langle v\rangle$, whose dimension is at least $p-2$. Lifting a subspace given by induction increases its dimension by one and proves the claim.

For nonsingular $B$, let $T$ be the invertible linear operator characterized by $B(Tv,w)=B(w,v)$. Applying this identity twice gives $B(Tv,Tw)=B(v,w)$. The $d$ homogeneous quadratics
$$
 Q_j(v)=B(v,T^jv),\qquad 0\le j<d,
$$
have a common nonzero root. Indeed, the indicator of their common zero set is $\prod_{j<d}(1+Q_j(v))$ over $\mathbb F_2$. Its degree is at most $2d<p$. Every monomial therefore omits at least one coordinate, so its sum over $V$ is zero modulo two. The number of common zeros is even, and the origin is one of them. This is the binary Chevalley–Warning argument.

Choose such a nonzero $v$, put $f(j)=B(v,T^jv)$ for $j\in\mathbb Z$, and observe
$$
 f(j)=B(T^{j+1}v,v)=B(v,T^{-j-1}v)=f(-j-1).
$$
It follows that $f(j)=0$ for all differences between two indices in $\{0,\ldots,d-1\}$. Thus $U=\langle v,Tv,\ldots,T^{d-1}v\rangle$ is totally isotropic. If $\dim U=d$, take $L=U$. Otherwise the first linear dependence among these iterates expresses one iterate in terms of its predecessors. Their span is then invariant under $T$, contains all the listed iterates and equals $U$. Invertibility gives $TU=U$. Consequently the left and right annihilators of $U$ coincide, because $B(x,u)=B(Tu,x)$ as $u$ ranges over $U$. Write $H$ for this common annihilator and $h=\dim U$. We have $0<h<d$, $U\subset H$ and $\dim H=p-h$ by nonsingularity. The induced form on $H/U$ has dimension $p-2h$. Induction and lifting give a totally isotropic space of dimension at least $h+\lfloor(p-2h-1)/2\rfloor=d$.

The dimension is sharp for every $p$. For odd $p$, nonsingularity gives the upper bound $\lfloor p/2\rfloor$. For $p=2h$ use $F=\mathbb F_{2^{2h}}$ with involution $\sigma(x)=x^{2^h}$, and choose a generator $c$ of $F^\times$. Define the nonsingular form $B(x,y)=\operatorname{Tr}_{F/\mathbb F_2}(cxy^\sigma)$. The asymmetry $T$ is multiplication by $c^\sigma/c$, by invariance of the trace under $\sigma$. This multiplier has order $2^h+1$. Its degree over $\mathbb F_2$ is $2h$, since every proper subfield has size at most $2^h$. Hence $T$ has no nonzero proper invariant subspace. A totally isotropic $h$-space would equal both its left and right annihilators by dimension, forcing $T$ to preserve it. This proves sharpness of the subspace lemma.

### From an isotropic subspace to blue cliques

Put $B(x,y)=x^TAy$. On each coset $x+L$, partition the admissible vectors $x+u$ by the pair of bits $(B(x,u),B(u,x))$. Admissibility $B(x+u,x+u)=1$ fixes their sum to $1+B(x,x)$, so there are at most two parts. For two vertices $x+u,x+v$ in the same part,
$$
 B(x+u,x+v)=B(x,x)+B(u,x)+B(x,v)=B(x+u,x+u)=1.
$$
This holds in either order. Every part is blue, giving at most $2^{1+p-\dim L}$ cliques, as asserted.

For symmetric $B$ there is a slightly smaller cover. Whenever admissible labels exist, $Q(x)=B(x,x)$ is a nonzero linear form. Its kernel carries an alternating form. Splitting off nonsingular two-dimensional planes and taking one generator of each together with the radical gives a totally isotropic $L\subset\ker Q$ of dimension at least $\lceil(p-1)/2\rceil$. The admissible affine hyperplane has at most $2^{\lfloor(p-1)/2\rfloor}$ cosets of $L$. At most two parts per coset give a blue cover of size $2^{1+\lfloor(p-1)/2\rfloor}$. Related rank bounds using the symmetrization of a binary bilinear form appear in Maire’s Section 3.1. [Maire, Section 3.1](https://ems.press/content/serial-article-files/26427)

### Affine flats and additive doubling

For arbitrary admissible joint labels $z_i=(a_i,b_i)$, write $B((a,b),(a',b'))=a\cdot b'$. Suppose there is no blue $K_k$, with $k\ge2$. Every affine $r$-dimensional flat $F=x+W$ contains at most
$$
   4(k-1)\,2^{r/2}                                                        \tag{5}
$$
vertices, counting multiplicity. Apply the subspace lemma to $B$ on the direction space $W$. For $r\ge1$, the flat comprises at most $2^{r-\lfloor(r-1)/2\rfloor}$ cosets of the resulting $L$. The same two-bit split on each coset gives at most $2^{1+r-\lfloor(r-1)/2\rfloor}\le4\,2^{r/2}$ blue cliques. At $r=0$ all labels coincide and form a single blue clique. In particular a union of $M$ such flats contains at most $4(k-1)M2^{r/2}$ vertices. This covers arbitrary subsets of graphs of affine maps $b=Aa+c$, or unions of $2^{o(k)}$ affine flats of dimension at most $k+o(k)$, with diagonal exponential base at most $\sqrt2$.

Every nonempty subset $S$ of the distinct labels consequently obeys
$$
 \frac{|S+S|}{|S|}\ \ge \left(\frac{|S|}{16(k-1)^2}\right)^{1/10}.                              \tag{6}
$$
For the direct covering argument, put $K=|S+S|/|S|$. Liao's refinement of the polynomial Freiman–Ruzsa theorem covers $S$ by at most $2K^9$ translates of a subspace of size at most $|S|$. Equation (5) gives $|S|\le8K^9(k-1)\sqrt{|S|}$. This already gives $K\ge(\sqrt{|S|}/(8(k-1)))^{1/9}$. [Liao, Theorem 2](https://arxiv.org/html/2404.09639v1#S1) · [Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/abs/2311.05762)

The stronger (6) holds in entropy form. Use base-two entropy and let $X$ have any distribution supported on these labels. Let $X'$ be an independent copy and put $c=\log_2(4(k-1))$. For a subspace $H$ of dimension $r$, write $Q=X+H$ for the random coset and $U_H$ for an independent uniform element of $H$. By (5), $H(X\mid Q)\le r/2+c$. Conditional on $Q$, $X+U_H$ is uniform in that coset. Hence the entropic Ruzsa distance satisfies
$$
 d[X;U_H]=H(X+U_H)-\tfrac12\bigl(H(X)+r\bigr)
     =\tfrac12H(X)+\tfrac12r-H(X\mid Q)
     \ \ge\ \tfrac12H(X)-c .
$$
Liao's entropic theorem gives a subspace $H$ with $2d[X;U_H]\le10d[X;X]$, where $d[X;X]=H(X+X')-H(X)$. Thus $H(X+X')\ge (11/10)H(X)-c/5$. Taking $X$ uniform on $S$ and $H(X+X')\le\log_2|S+S|$ proves (6). The conclusion applies hereditarily to every choice of $S$. [Liao, Theorem 4](https://arxiv.org/html/2404.09639v1#S1)
