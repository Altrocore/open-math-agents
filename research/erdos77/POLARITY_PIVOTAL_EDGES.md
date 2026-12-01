# Pivotal blue edges in the ordered binary polarity sample

Fix $\varepsilon>0$, let $p=k-1$, and let $N\ge 2^{(1/2+\varepsilon)k}$. Independently at each of the $N$ ordered positions, choose a uniform pair $(a_i,b_i)$ with $a_i\in V=\mathbb F_2^p$, $b_i\in V^*$ and $b_i(a_i)=1$. For $i<j$, color $ij$ blue if $b_j(a_i)=1$ and red otherwise. There is no red $K_k$. On a red clique, the matrix of pairings in forward order is lower triangular with diagonal entries one, so the clique has order at most $p$. [Ordered model in Bradač, *Off-diagonal Ramsey numbers*, Section 3](https://arxiv.org/html/2605.28793v3#S3)

Call a blue edge red-pivotal if recoloring that edge alone creates a red $K_k$. With probability tending to one, all but $o(N^2)$ blue edges are red-pivotal, and their number is $(1/2+o(1))\binom N2$. Consequently, if each blue edge is independently recolored red with probability $q_k$ and $q_kN^2\to c\in[0,\infty)$, then
$$
\Pr(\text{the recolored graph contains a red }K_k)\longrightarrow 1-e^{-c/4}.
$$
If $q_kN^2\to\infty$, this probability tends to one. The statement concerns the red cap, regardless of the original blue clique number.

## A full-rank red clique

In the same model in dimension $P$, let $t\le P$. The probability that a prescribed $t$-set is a red clique is
$$
P_t=2^{-\binom t2}\prod_{j=1}^t\frac{2^P-2^{j-1}}{2^P-1}
   \ge c_0\,2^{-\binom t2},
\qquad c_0=\prod_{i\ge1}(1-2^{-i})>0.
$$
Expose labels in order. For a red clique, the first-coordinate vectors must be independent, by triangularity. Given independent previous vectors, the factor for the new first coordinate to extend them is the fraction in the product. Its second coordinate is uniform subject to the diagonal condition. Annihilating all preceding first coordinates then costs $2^{-(j-1)}$ at step $j$. The same triangularity also implies independence of the second-coordinate covectors.

Now fix $s$ labels drawn from one successful clique and prescribe them at their shared positions in another proposed $t$-set. Expose its unshared labels in order. Each new first coordinate must annihilate the later shared covectors. If there are $L$ of them, their independence gives probability
$$
\frac{2^{P-L}-1}{2^P-1}\le 2^{-L}.
$$
For a successful completion the first-coordinate vectors seen so far must remain independent. On those histories the new covector annihilates the preceding first coordinates at cost $2^{-(j-1)}$ as above. Each pair other than those between two shared vertices is counted once, so the conditional completion probability is at most $2^{-\binom t2+\binom s2}$.

For independent uniform $t$-sets in a sample of $m$ positions, the probability of an overlap of at least $s$ is bounded by $(t^2/m)^s$. This follows by choosing $s$ positions of the first set and bounding the chance that the second contains them. Disjoint pairs give independent clique events. The normalized variance of the red clique count is therefore at most
$$
c_0^{-1}\sum_{s=1}^t(t^2/m)^s2^{\binom s2}
\le c_0^{-1}\sum_{s=1}^t\left(t^2 2^{(t-1)/2}/m\right)^s.
$$
In particular the sample contains a red $K_t$ with probability tending to one whenever $m/(t^2 2^{(t-1)/2})\to\infty$.

## Isolating one blue edge

Fix a blue pair $x<y$ and condition on its two labels. Assume $a_x\ne a_y$. Put $d=a_x+a_y$ and $H=\ker b_x\cap\ker b_y$. The covector $b_y$ takes value one on both $a_x$ and $a_y$, so $d\in\ker b_y$ and
$$
\operatorname{span}(a_x,a_y)\cap\ker b_y=\{0,d\}.
$$
Use one block of fresh positions before $x$ and another between $x$ and $y$. Look for $u$ in the first block and $v$ in the second with
$$
a_u\in H\setminus\{0,d\},\qquad a_v=a_u+d,\qquad
b_v(a_u)=b_v(a_x)=0.
$$
These vertices occur in order $u,x,v,y$. The two edges from $u$ to $x,y$ are red by the choice of $H$. The edges from $u,x$ to $v$ are red by the two conditions on $b_v$, and $vy$ is red because $b_y(a_v)=b_y(a_u)+b_y(d)=0$. Thus $xy$ is their only blue edge. The four first-coordinate vectors span dimension three, since $a_u$ lies outside $\operatorname{span}(a_x,a_y)$ and $a_v=a_u+a_x+a_y$.

If the two blocks each have size $L$, the probability for a specified $(u,v)$ to work is
$$
\frac{|H\setminus\{0,d\}|}{4(2^p-1)^2}\asymp 2^{-p}.
$$
Indeed $a_u,a_x,a_v$ are independent, so the two restrictions on $b_v$ have probability $1/4$ given $b_v(a_v)=1$. The kernel intersection has codimension at most two. Disjoint pairs give independent indicators. For two pairs sharing one vertex, condition on its full label. In either direction a matching vertex must have one prescribed first coordinate. This bounds the joint probability by $(2^p-1)^{-2}$. If $X$ counts working pairs, then
$$
\mathbb EX\asymp L^2 2^{-p},\qquad
\operatorname{Var}X\le\mathbb EX+O(L^3 2^{-2p}).
$$
For $L=\lceil 2^{(1/2+\varepsilon/2)k}\rceil$, the variance is $o((\mathbb EX)^2)$ uniformly in the conditioned anchor labels.

Let $A=\operatorname{span}(a_u,a_x,a_v,a_y)$ and use a fresh block of $L$ positions after $y$. Retain labels with $a\notin A$ and $b|_A=0$. Each is retained with probability
$$
2^{-3}\frac{2^p-2^3}{2^p-1},
$$
independently conditional on the selected anchors. Given retention, the projected vector and covector have the original label law on $V/A$, of dimension $p-3=k-4$. Edges among retained vertices are unchanged by projection. With probability tending to one, the retained sample has order at least $L/16$. The full-rank clique estimate gives a red $K_{k-4}$ there. All four anchors send red edges to its vertices, giving a $k$-set with $xy$ as its only blue edge.

## Simultaneous count and independent recoloring

Put $m=\lfloor N/k\rfloor$. The pairs $x<y$ with fewer than $m$ positions before $x$, between $x$ and $y$, or after $y$ number $O(Nm)=o(N^2)$. For each other pair, take $m$ positions from each of the three intervals and split those positions into $B=\lfloor m/L\rfloor$ triples of blocks of size $L$. Given the labels at $x,y$, the trials in the triples are independent. Each succeeds with probability at least $1/2$ for large $k$ whenever the pair is blue and $a_x\ne a_y$. A Chernoff bound gives at least $B/4$ successful triples except with probability $\exp[-\Omega(B)]$. Since $B/\ln N\to\infty$ uniformly for the stated sample orders, a union bound establishes this simultaneously for all eligible pairs. The resulting completions for a fixed pair are vertex-disjoint outside $x,y$.

The number of pairs with repeated first coordinates is $o(N^2)$ in probability, by its expectation $\binom N2/(2^p-1)$. The blue edge density tends to $1/2$ in probability. Its expectation is $1/2+O(2^{-p})$ and its variance is $O(N^{-1})$, as disjoint pairs use independent labels. This proves the claimed pivotal count.

Let $E_B$ be the number of blue edges and $E_*$ the number of red-pivotal blue edges before recoloring. Conditional on the original sample, the probability of avoiding a red $K_k$ is between $(1-q_k)^{E_B}$ and $(1-q_k)^{E_*}$. The lower bound is the event that no blue edge is recolored. For the upper bound, recoloring a pivotal edge creates a red clique that further blue-to-red changes cannot destroy. Both edge counts are $(1/4+o(1))N^2$ in probability, which gives the stated limits by boundedness.

## Recoloring chosen after sampling

In the same setting, put $m=\lfloor N/(4k)\rfloor$ and
$$
L=\lceil 2^{(1/2+\varepsilon/2)k}\rceil,qquad B=\lfloor m/L\rfloor .
$$
With probability tending to one, after deleting any set of at most $\lfloor B/8\rfloor$ vertices, every choice of blue edges to recolor red leaves a monochromatic $K_k$. The deletion and recoloring choices may both depend on the whole sample. In particular $\lfloor B/8\rfloor$ is of order $N/[k2^{(1/2+\varepsilon/2)k}]$.

First, the previous completion argument works with this smaller $m$ on all pairs having at least $m$ positions before the first endpoint, between the two endpoints, and after the second. It also extends to repeated first-coordinate labels. For a blue pair $x<y$ with $a_x=a_y$, take $A=\langle a_x\rangle$ and use just one block after $y$. Retain $a\notin A$ and $b|_A=0$, which has probability $2^{-1}(2^p-2)/(2^p-1)$. The projected law is the original law in dimension $p-1=k-2$. A red $K_{k-2}$ in the quotient therefore completes the pair with $xy$ as the only blue edge. Conditional on the pair, disjoint triples of blocks still give independent trials, each with success probability at least $1/2$ for large $k$. Thus with probability tending to one **every** blue pair in the specified positions, including repetitions, has at least $B/4$ completions that are disjoint outside its endpoints.

We next find blue cliques whose pairs satisfy these spacing conditions. For $1\le i\le k$, take the ordered bin
$$
I_i=\{(2i-1)m+1,\ldots,2im\}.
$$
Each bin has size $m$. There are at least $m$ unused positions between any two bins and at both ends of their union. Split each bin into $B$ subbins of size $L$, discarding its remainder. For a fixed subbin index use only the corresponding subbin of each of the $k$ bins. We show that with probability $1-o(1)$ these subbins contain an original blue clique with one vertex per bin. Distinct subbin indices use disjoint independent labels.

Fix $z\in V^*$ nonzero. Use first vectors satisfying $z(a)=1$ and put $u=b+z$. Given $a$, the covector $u$ is uniform with $u(a)=0$. Between such labels the blue condition is $u_j(a_i)=0$ for $i<j$. Choose $\eta=\min\{\varepsilon/16,1/16\}$ and $d=\lceil\eta k\rceil+1$. The first $2d$ subbins will supply one pair per successive two subbins. After choosing $r$ pairs, write $W$ for the span of their first vectors. Maintain $\dim W=r$. In the next two subbins keep $z(a)=1$, $a\notin W$ and $u|_W=0$. Each vertex qualifies with probability at least $2^{-r}/4$, independently conditional on the earlier choices. At $r=0$, the projected vectors are uniform on $z(a)=1$. For $r>0$, every coset of $W$ has the same number of lifts with $z(a)=1$, so the qualifying projections are uniform on the nonzero vectors of $V/W$. For each retained $a$, $u$ projects to a uniform covector with zero pairing with its projected first vector. [Birthday step and quotient law](NOISY_ORDERED_POLARITY.md#large-dimensions-and-the-birthday-step)

With probability $1-o(k^{-1})$ each of the two subbins has at least $L2^{-r}/8$ qualifying vertices. Choose a pair whose projected first vectors coincide. Conditional on the qualification indicators, the pair count has mean at least a constant times $L^2 2^{-p-r}$ and variance at most the mean. Indeed, the projection support has size at most $2^{p-r}$, and two equality indicators sharing one endpoint are independent because the projections are uniform. The mean grows exponentially in $k$ uniformly for $r<d$. The new pair has an internal blue edge, sees all earlier vertices in blue, and adds one dimension to $W$. A union bound over the $d$ pair selections gives the prefix with probability $1-o(1)$.

In each remaining subbin apply the same filter at rank $d$. With probability $1-o(1)$ all remaining subbins have at least $U=\lfloor L2^{-d}/8\rfloor$ qualifying labels. Conditional on the indicators, take the first $U$ such labels in each subbin. Their projections are independent with the zero-diagonal law in dimension $P=p-d$. Write $t=k-2d$ for the number of remaining bins. Then $P-t=d-1\ge\eta k$ and $\log_2 U\ge t/2+(\varepsilon/2)k-O(1)$.

The zero-diagonal second-moment proof applies to these transversals. For one fixed choice of a vertex per bin, requiring both lists of projected vectors and covectors to be independent still gives witness probability $(1-o(1))2^{-\binom t2}$. For two choices sharing $s$ positions, the normalized joint probability is at most $(1+o(1))2^{\binom s2}$ by the same ordered exposure. Two uniform choices coincide on any prescribed $s$ bins with probability $U^{-s}$. Hence the sum of nonzero-overlap contributions is bounded by
$$
(1+o(1))\sum_{s=1}^t\binom ts U^{-s}2^{\binom s2}
\le (1+o(1))\sum_{s=1}^t\left(t2^{(t-1)/2}/U\right)^s=o(1).
$$
This gives a blue transversal in the remaining bins with probability $1-o(1)$. All its vertices see the prefix in blue by the filter. [Zero-diagonal witness estimates](NOISY_ORDERED_POLARITY.md#a-residual-clique-calculation)

For large $k$ each subbin index thus succeeds with probability at least $3/4$. A Chernoff bound gives at least $B/2$ disjoint blue cliques except with probability $\exp[-\Omega(B)]$. Intersect this event with the simultaneous completion event. At most $\lfloor B/8\rfloor$ vertex deletions leave at least one of the blue cliques intact and at least one completion intact for every edge of that clique. If its edges stay blue, the clique survives. If one of its edges is recolored, the surviving completion for that edge is red. Further blue-to-red changes preserve that red clique.

The deterministic implication for any retained set of vertices is [formalized in Lean](PolarityRepair.lean). An [exact finite enumeration](verify_polarity.py) checks the unique-edge configurations and the certified clique counts in small dimensions. The [rank-deficit argument](POLARITY_RANK_DEFICIT.md) iterates the construction in successive quotients.
