# Independently recoloring edges between blocks at large Ramsey indices

Write $M_k=R(k,k)-1$. Suppose $k$ is a record for $\log M_k-\alpha k$ among indices $2,\ldots,k$. Take two copies of the same coloring on $M_k$ vertices, preserve both interiors and choose independent fair cross edges. If
$$
1<\tau<2,\qquad \alpha>\frac{\tau\log 2}{2(2-\tau)},
$$
then with probability tending to one the join contains exponentially many vertex-disjoint monochromatic $K_{\lfloor\tau k\rfloor}$'s of one color. The same conclusion holds inside the original $M_k$ vertices if any actual extremizer is split into three prechosen parts of comparable order and its cross edges recolored independently and fairly. All the cliques can use the same two parts. The third part guarantees a match between two arbitrarily colored interiors.

At $\tau=1.1$ the sufficient record base is $2^{11/18}=1.527435\ldots$, with strict inequality. As $\tau$ decreases to $1$ the threshold decreases to $\sqrt2$. More parts give a lower threshold and a stronger packing result.

## Clique distributions after deletions

Fix $d\ge2$, $q\to\infty$, and put $L=R(q,q)$. Consider $2d-1$ disjoint internally colored blocks, each with at least $n$ vertices. Restrict each to $n$ vertices in advance. Assume $4L<n$. In each block choose a random set $U$ by independently retaining vertices with probability $p=4L/n$.

Each block has a color $c$ such that, for **every** deletion of at most $n/4$ vertices, the remainder $D$ satisfies
$$
\Pr(U\cap D\text{ contains a }c\text{-colored }K_q)\ \ge\ 1/3
$$
for large $q$. To see this, take remainders $D_R,D_B$ minimizing the red and blue probabilities, respectively. Their intersection contains at least $n/2$ vertices, so its sample has mean at least $2L$ and contains at least $L$ vertices with probability $1-o(1)$ by a binomial tail bound. Such a sample contains a monochromatic $K_q$. Using the same $U$ for both remainders shows that the two minima sum to at least $1-o(1)$.

Fix $d$ blocks with the same such color $c$. For two identical blocks one can assign the same color to both directly. Fix any allowed remainder in each selected block. In block $j$, condition on finding a $c$-colored $K_q$ in the sample of its remainder and choose the first one in a fixed ordering. The resulting probability law $\nu_j$ on $q$-cliques satisfies, for every vertex set $S$,
$$
\Pr_{C\sim\nu_j}(S\subseteq C)\le3p^{|S|}.
\tag{1}
$$
Indeed, a selected clique containing $S$ requires the original sample to contain $S$. The common color and the $d$ blocks were chosen before the deletions and before recoloring.

## The probability of missing a clique

Suppose the cross edges between the $d$ selected blocks are independent and each has probability at least $w$ of color $c$, where $0<w<1$ is fixed. Each indicator of color $c$ dominates an independent Bernoulli $w$ indicator, by coupling with independent uniforms. It suffices to look for cliques using these latter indicators.

Put $\xi=\log(1/w)$ and $A=\log(n/L)$. Let $q=\Theta(k)$ and $A=O(k)$ with $d$ fixed. Suppose for a fixed $\epsilon>0$ and all sufficiently large $k$ that
$$
A\ \ge\ (d-1)q\xi/2+\epsilon k .                                      \tag{2}
$$
For any fixed allowed deletions the probability of finding no $c$-colored $K_{dq}$ with $q$ vertices from each selected block is at most
$$
\exp\{-\exp(2A-O(\log k))\}.                                             \tag{3}
$$

For a tuple $\mathbf C=(C_1,\ldots,C_d)$ of internal cliques, put $a_{\mathbf C}=\prod_j\nu_j(C_j)$ and $a_*=\max_{\mathbf C}a_{\mathbf C}$. Keep its witness event with probability $a_{\mathbf C}/a_*$ using a private independent coin for each tuple. A counted witness requires its coin and all $e=\binom d2 q^2$ cross edges. These are conjunctions of independent indicators. The expected count is $\mu=w^e/a_*$. By (1), $a_*\le3^d(4L/n)^{dq}$, hence (2) gives $\mu\ge\exp(\Omega(k^2))$.

Take two independent tuples with law $\prod_j\nu_j$, and write $i_j$ for their intersection size in block $j$. They have $J=\sum_{j<\ell}i_j i_\ell$ common cross edges. For distinct tuples the private coins are independent. Their total contribution to the ordered Janson dependency sum, divided by $\mu^2$, is bounded by $\mathbb E[w^{-J}\mathbf1_{J>0}]$. For the diagonal pairs the normalized contribution is $1/\mu$. These formulas follow by multiplying each joint probability by its two private-coin factors and using $\sum_{\mathbf C}a_{\mathbf C}=1$.

For a fixed first clique, (1) and a union bound give $\Pr(i_j\ge a)\le3\binom qa(4L/n)^a$ for $1\le a\le q$. The overlaps in different blocks are independent. Thus the off-diagonal contribution is at most $3^d$ times the sum over overlap vectors with at least two positive entries of
$$
\exp\left\{-A'\sum_j i_j+\xi\sum_{j<\ell} i_j i_\ell\right\},
\qquad A'=A-\log(4q).
$$
On any fixed positive support the exponent is affine separately in each coordinate, so its maximum occurs at a corner with all positive entries $1$ or $q$. If all are $1$, the exponent is at most $-2A'+O_d(\xi)$. If any entry is $q$, use $2i_j i_\ell\le q(i_j+i_\ell)$ and (2) to bound the exponent by $-\Omega(k^2)$. Since $A=O(k)$, these terms and $1/\mu$ are negligible compared with $\exp(-2A)$. The number of overlap vectors is at most $(q+1)^d$. Applying Janson's inequality in the form $\Pr(X=0)\le\exp[-\mu^2/(2\bar\Delta)]$, with $\bar\Delta$ the ordered dependency sum including the diagonal, proves (3). Absence of an unthinned witness implies absence of a counted witness. [Janson and Warnke, *The lower tail: Poisson approximation revisited*](https://arxiv.org/abs/1406.1248)

## Disjoint cliques at records

Take a sequence of $\alpha$-records $k\to\infty$, set $t=\lfloor\tau k\rfloor$, $q=\lceil t/d\rceil$, and choose $2d-1$ preassigned blocks of minimum order $n=M_k\exp(-o(k))$. For $1<\tau<d$ the record inequality gives
$$
A=\log(n/R(q,q))\ge\alpha(k-q)-o(k).
$$
Here $R(q,q)=M_q+1$ changes the logarithm by $o(1)$. Thus (2) follows from
$$
\alpha>\frac{\tau(d-1)}{2(d-\tau)}\log(1/w).                             \tag{4}
$$
The cross-edge assumption holds, for example, if both colors have probability at least $w$ independently on every cross edge. Only the common color on the selected pairs of blocks needs this lower bound.

More quantitatively, choose $0<b<\min\{\alpha,2\alpha(1-\tau/d)\}$ and put $m=\lfloor e^{bk}\rfloor$. The record gives $\log n\ge\alpha k-o(k)$, so $m<n/4$ eventually. There are at most $\exp(O(km))$ ways to delete at most $m$ vertices, because $M_k<4^k$. By (3) the probability that any such deletion destroys every witness tends to zero. Greedily remove $t$ vertices of a witnessed $K_{dq}$ at a time, making a $K_t$ of color $c$ on those vertices. This gives at least $\lfloor m/t\rfloor$ disjoint copies on the same $d$ blocks. The estimate applies to deletions chosen after inspecting the entire recoloring.

For three blocks take $d=2$. With fair crossings this gives the opening bound. With $2d-1$ comparable blocks and $d$ fixed but sufficiently large, (4) holds for every fixed $\tau<2\alpha/\log2$ in the fair case. At $\tau=1.1$ the infimum of the resulting sufficient bases is $2^{0.55}=1.464085\ldots$.

## What would allow a color-reversed copy to survive?

Along the tilted records above, let $G$ be any internally colored graph of order $N=M_k$. Join $G$ to its color reversal by fair independent cross edges, and let $s$ be the probability that the join avoids monochromatic $K_t$'s. Set $q=\lceil t/2\rceil$, $L=R(q,q)$ and suppose the strict two-block condition (4) holds with $w=1/2$. In a uniform $L$-subset of $G$, at least one fixed color $c$ appears on a $K_q$ with probability at least $1/2$. Let $\bar c$ be its opposite. For **every** $U\subseteq V(G)$ with $|U|\ge\eta N$, where $\eta>0$ is fixed, let $\beta_U$ be the probability that a uniform $L$-subset of $U$ contains a $\bar c$-colored $K_q$ in the original $G$. Then, if $s>0$,
$$
\beta_U\ \le\ \log(1/s)\exp[-2\log(N/L)+O_\eta(\log k)] .               \tag{5}
$$
In particular, if $s$ is bounded below, the same opposite color has probability at most $\exp[-(2\alpha(1-\tau/2)-o(1))k]$ uniformly over all these $U$. This is a necessary condition from equal-size clique pairs. The separate unequal-size argument can force a crossing clique at sufficiently small positive $\tau-1$ even when the two interiors favor opposite colors.

For $\beta_U>0$, sample a uniform $L$-set on the first side and one inside the reversed copy of $U$ on the second. Condition separately on seeing $c$ on each side and choose a $c$-clique from each. Inclusion of any fixed $a$ vertices in a uniform $L$-sample from $m$ vertices has probability at most $(L/m)^a$. The constants in (1) are now $2$ and $1/\beta_U$ on the two sides, with $p=L/|U|$ as a common upper bound on the sampling ratio. In the Janson calculation each overlap vector with two positive entries acquires a factor at most $2/\beta_U$. The reciprocal mean also satisfies $1/\mu\le (2/\beta_U)(L/|U|)^{2q}2^{q^2}$. The same corner estimate therefore gives $\bar\Delta/\mu^2\le\beta_U^{-1}\exp[-2\log(N/L)+O_\eta(\log k)]$. Avoidance excludes every counted witness. Solving the resulting Janson bound for $\beta_U$ gives (5), with $\beta_U=0$ immediate. The set $U$ and the original coloring may be chosen arbitrarily before the cross edges are exposed.

## Almost spanning packings in many blocks

For the many-block conclusion one can use the actual order at a single index. Suppose $N\le4^k$ and $\log N/k\ge\alpha-o(1)$ with $\alpha>0$. Partition the vertices into $k$ blocks of sizes differing by at most one, keep arbitrary internal colors, and color the cross edges independently with both color probabilities at least $w>0$. For any fixed $1<\tau<2\alpha/\log(1/w)$, with probability tending to one **every maximal vertex-disjoint packing** of monochromatic $K_{\lfloor\tau k\rfloor}$'s leaves only $O_{\alpha,\tau,w}(N/k)$ uncovered vertices.

Choose a fixed $d>\tau$ so large that
$$
\alpha-\frac{\tau\log4}{d}>\frac{(d-1)\tau\xi}{2d},
\qquad \alpha>\frac{2\tau\log4}{d}.
$$
Put $n=\lfloor N/k^2\rfloor$ and $q=\lceil\lfloor\tau k\rfloor/d\rceil$. The binomial Ramsey bound gives $L\le4^q$. The first inequality gives (2). The second gives $2A-\log N=\log N-2\log L-O(\log k)\ge\Omega(k)$. For any fixed vertex subset with at least $n$ representatives in each of $2d-1$ initial blocks, restrict to $n$ in each, and choose its common-color $d$ blocks using only their interiors. By (3) failure has probability $\exp(-N\exp(\Omega(k)))$. A union bound over all $2^N$ subsets shows that every such subset contains a monochromatic $K_t$. A residual set with fewer than $2d-1$ eligible blocks has size at most $(2d-2)\lceil N/k\rceil+k n$. This proves the claim, including adaptive choices of the packing.

For $w=1/2$, the scale $2\log_2N$ is the upper benchmark for a conclusion uniform over arbitrary interiors. If the interiors also start as independent fair colors, the whole graph is fair, and $\Pr(K_t\text{ monochromatic somewhere})\le2\binom Nt2^{-\binom t2}\to0$ when $t\ge(2+\epsilon)\log_2N$. Averaging gives deterministic interiors with this same vanishing conditional probability. This sharpness statement concerns unrestricted interiors.

## What this implies for Erdős #77

Every $\alpha<\limsup_k\log M_k/k$ has arbitrarily large tilted records since $\log M_k-\alpha k$ is unbounded above. If that limsup exceeds $\log\sqrt2$, some $\tau>1$ satisfies the three-block test for fair edges at infinitely many actual records. It follows that independent recoloring typically creates oversized cliques even inside the original order. The original cross edges of a true extremizer still give a deterministic completion avoiding $K_k$. The probability estimates control the frequency of such completions under the specified recoloring model. Establishing convergence still requires a comparison of the actual extremal orders at larger indices.
