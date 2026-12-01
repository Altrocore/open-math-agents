# Selecting between two oppositely colored polarity graphs

Consider two independent copies of Bradač’s ordered binary polarity construction on the same $N$ vertices. A selector can prescribe which copy supplies each edge, with the colors reversed in the second copy. If both vector dimensions tend to infinity, the expected number of monochromatic $k$-cliques still exceeds $N$ at every exponential base above $\sqrt 2$. This holds for every selector fixed before the labels are drawn. [Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

## Model and finite bound

Layer $i\in\{1,2\}$ has its own fixed vertex order and dimension $p_i\ge1$. Independently at every vertex $v$ and in every layer, choose $a_v$ uniformly among the nonzero vectors of $\mathbb F_2^{p_i}$. Given $a_v$, choose $b_v$ uniformly subject to $a_v\cdot b_v=1$. The bit of an edge $uv$ with $u$ earlier than $v$ in that layer is $a_u\cdot b_v$. Bit one means red in layer 1 and blue in layer 2. The selector assigns each unordered edge to one layer. Random selectors and orders independent of the labels are covered by conditioning.

Let $P_k$ be the probability that a uniform $k$-subset is monochromatic, averaging over the labels as well. Let $2\le l\le k$, $d=\lceil k/l\rceil$, $p_*=\min(p_1,p_2)$ and $R_l=R(l,l)$. Suppose

$$
d\le p_*,\qquad \left\lfloor\frac N{2d}\right\rfloor\ge\max(R_l,2l).
$$

For $m=\binom k2$ the following lower bound already applies to one fixed output color, chosen using only the selector:

$$
P_k\ \ge\ 2^{-m-k(d+1)}(8d)^{-k}
               \left(2\binom{R_l}{l}\right)^{-d}.                       \tag{1}
$$

**Finding the packets.** Form $2d$ disjoint blocks of size $B=\lfloor N/(2d)\rfloor$. Within each block every $R_l$-subset contains an $l$-clique in some selector color. Sampling an $R_l$-subset and then an $l$-subset of it shows that at least a proportion $1/\binom{R_l}{l}$ of all $l$-sets are monochromatic in the selector. Some color therefore occurs on at least a proportion $\alpha=1/(2\binom{R_l}{l})$ of the $l$-sets in that block. At least $d$ blocks have the same such color $C$. The same lower bound $\alpha$ holds for shorter sets within these blocks by randomly discarding elements of an $l$-set.

Sample $k$ distinct vertices in order. Prescribe $l$ consecutive draws from each of the first $d-1$ chosen blocks and $k-(d-1)l$ from the last. At each draw the required block still contains at least $B-l+1\ge B/2\ge N/(8d)$ available vertices. Given the prescribed block memberships, the groups drawn within different blocks are independent uniform subsets. With probability at least $(8d)^{-k}\alpha^d$, each group is a $C$-clique in the selector. Call these groups packets. All edges assigned to the other layer join different packets. The drawing order used here only samples the subset. The two layer orders can be arbitrary.

**Realizing the dots.** Choose the output color requiring bit one in layer $C$ and bit zero in the other layer. In layer $C$ choose a fixed nonzero covector $z$ and require $a_v\cdot z=1$ at each selected vertex. This costs a probability factor of at least $2^{-k}$. In the zero layer, require the first $d$ coordinates of $a_v$ to equal the unit vector $e_g$ for vertices of packet $g$. Each requirement has probability $2^{p_i-d}/(2^{p_i}-1)\ge 2^{-d}$, so this costs at most $dk$ bits.

Now fix any first labels satisfying these requirements. If $v$ receives $h$ selected forward edges in a layer, their required values impose $h$ linear equations on the uniform affine space $a_v\cdot b_v=1$. A consistent system has probability at least $2^{-h}$ because its additional codimension is at most $h$. In layer $C$, $b_v=z$ witnesses consistency. In the zero layer, the covector reading the coordinate of $v$’s packet witnesses consistency. It reads one on $a_v$ and zero on every queried predecessor, since each lies in a different packet. The second labels are conditionally independent across vertices and layers. The sum of $h$ over receivers in both layers is exactly $m$. Multiplying the probabilities gives (1).

## Consequences at exponential order

Fix $\kappa>0$, assume $N\ge 2^{\kappa k}$ and let $p_*\to\infty$ at any rate. Set $l=\max(\lceil\sqrt k\rceil,\lceil k/p_*\rceil)$. Then $l=o(k)$ and $d\le p_*$. The binomial Ramsey bound $R_l\le 4^l$ gives the block-size hypothesis for all sufficiently large $k$. As $\log_2\binom{R_l}{l}\le2l^2$ and $d\le k/l+1$, (1) gives

$$
\log_2 P_k\ge -\binom k2
   -O\left(k^{3/2}+\frac{k^2}{p_*}+k\log k\right).
$$

In particular $\liminf P_k^{1/\binom k2}\ge 1/2$. For any fixed $\gamma>0$ and $N\ge 2^{(1/2+\gamma)k}$, the expected number $\binom Nk P_k$ exceeds $N$ by a factor of at least $2^{(\gamma-o(1))k^2}$. Thus subtracting one vertex per expected clique cannot certify an improved diagonal base through this interpolation. The argument bounds an expectation. Proving that every realization contains a clique or bounding what remains after deletions chosen to hit overlapping cliques would require additional information.

Bounded dimensions can allow the selector itself to encode the entire graph. At $p_1=p_2=1$ every admissible pair is $(1,1)$, and the two layers produce opposite constant colors. Choosing the selector gives exactly any desired two-coloring. This example does not determine the behavior when just one dimension stays bounded.

## A smaller loss when the dimension sum exceeds $k$

If $p_1+p_2\ge(1+\epsilon)k$ for fixed $0<\epsilon<1$ and $N\ge2^{\kappa k}$, then $P_k\ge 2^{-m-O_\epsilon(k)}$. Here is a proof which also covers unequal dimensions. Put $\eta=\epsilon/6$. The two selector-mask densities sum to one, so one mask $F$ of density $x$ has dimension $p_i\ge(x+3\eta)k$. Choose the output color that requires zero on $F$.

There is a vertex set $U$ of order $\Omega_\epsilon(N)$ on which $F$ has maximum degree at most $(x+\eta)(|U|-1)$. When $x+\eta\ge1$, take all vertices. Otherwise put $\rho=1-x-\eta$ and successively delete vertices of degree below $\rho(s-1)$ in the complementary mask on the current $s$ vertices. Writing $u$ for the surviving order, the deleted-edge budget gives

$$
(1-x)\binom N2\le \rho\left(\binom N2-\binom u2\right)+\binom u2.
$$

Thus $\binom u2\ge\eta\binom N2$ and the final minimum complementary degree is at least $\rho(u-1)$.

A uniform $k$-set falls inside $U$ with probability $2^{-O_\epsilon(k)}$. Conditional on this, every selected vertex has at most $(x+2\eta)k$ selected $F$-neighbors with probability $1-o(1)$, by the hypergeometric tail bound for each vertex conditional on its inclusion, followed by a union bound over the $k$ sampled positions. Fix such a set. For any receiver and its $h\le(x+2\eta)k$ queried predecessors in the zero layer, their $h+1$ uniform nonzero first vectors are linearly independent except with probability at most $2^{h+1}/(2^{p_i}-1)$, by sequential exposure. The union bound over receivers costs $O(k2^{-\eta k})$. Given simultaneous independence, the $h$ zero requirements at each receiver have exactly conditional probability $2^{-h}$. In the other layer the fixed-covector argument above costs at most $k$ extra bits. This proves the stronger estimate.
