# Blue cliques surviving deletion in the ordered polarity sample

Let $p$ tend to infinity. In its original order, take $N$ independent uniform pairs $(a,b)$ in $V\times V^*$, where $V=\mathbb F_2^p$ and $b(a)=1$. Two positions $i<j$ are blue when $b_j(a_i)=1$. Write $t/p\to1+\lambda$, with $t\ge p-1$, and $\log_2 N/p\to\gamma$.

**Theorem.** Suppose $\lambda>0$, $1/2<\gamma<1$ and
$$
                  2(1-\gamma)(1+2\lambda)\le1.                    \tag{1}
$$
The same conclusion holds for $\lambda=0$ and any $1/2<\gamma<1$. For each constant $\varepsilon>0$, with probability tending to one, every deletion of at most $(1-\varepsilon)N/t$ vertices leaves an ordered blue $t$-clique. For each fixed pair on the boundary of (1) with $\lambda>0$, the conclusion persists on some open neighborhood of that pair.

For Bradač’s near-diagonal construction, put $p=(1-\delta)m+O(1)$ and seek a blue clique of size $t=m+O(1)$, where $0<\delta<1$ is fixed. The order supplied by Theorem 1.4 has $\log_2 N/p\to(1+3\delta)/(2(1+\delta))$ when its blue forbidden size is $(1+\delta)m+O(1)$. This gives equality in (1). Thus even $(1+\eta)m$-vertex blue cliques survive deletions of the size in the theorem, for some $\eta=\eta(\delta)>0$. On the exact diagonal $p=k-1$, any fixed $1/2<\log_2 N/k<1$ bounded away from the endpoints gives the same deletion conclusion with $t=k$. All these probability statements apply also to a uniformly ordered sample without replacement. Indeed the probability of any repeated full label is at most $\binom N2/((2^p-1)2^{p-1})=o(1)$ for $\gamma<1$. An exceptional forward ordering selected on the full label set is outside the conclusion. The trimming argument below allows deletion of a positive fraction of the vertices and a simultaneous positive multiple of $N^2/t$ edge changes. The allowed fraction for simultaneous edge edits depends on the parameter margin. With vertex deletions alone, the final theorem below forces a blue clique in every retained subset of size at least $N^{1-\xi}$ for some $\xi>0$. [Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

## Clique witnesses

The final sections allow all labels of the sample to influence the chosen vertex order. On the diagonal, the threshold for this random construction is exactly \(\sqrt2\) when retaining order \(N^{1-o(1)}\). Achieving a larger rate with a typical sample would also require changing a positive fraction of pairs if the output still uses a rank-\(p\) encoding in any vertex order. [All orders and the diagonal threshold](#all-vertex-orders-on-the-same-sample) · [Edge repair theorem](#edge-changes-with-independently-chosen-input-and-output-orders)

Divide the first $tM$ positions into $t$ consecutive blocks of size $M=\lfloor N/t\rfloor$. Fix a nonzero covector $z$. A uniform complete flag is a nested sequence $0=F_0\subset F_1\subset\cdots\subset F_p=V$ with $\dim F_r=r$. Use only flags with $z|_{F_1}\ne0$, a fraction greater than $1/2$. Assign the blocks the ranks $1,\ldots,p-1$ in increasing order, repeating $h=\lfloor p/2\rfloor$ an additional $L=t-p+1$ times.

A vertex in a block of rank $r$ qualifies for $F$ if
$$
 z(a)=1,\quad a\in F_r\setminus F_{r-1},\qquad
 u=b+z\in F_r^\perp\setminus F_{r+1}^\perp.                        \tag{2}
$$
These conditions imply $b(a)=1$. Every choice of one qualifying vertex per block gives a blue clique, since a later $u$ vanishes on every earlier $a$. For each good flag the one-vertex success probability $P_r$ depends only on $r$. There are $2^{r-2}$ choices for $a$ if $r\ge2$, one at $r=1$, and $2^{p-r-1}$ for $u$. The total number of admissible pairs is $(2^p-1)2^{p-1}$. Thus $P_r\asymp 2^{-p}$ with absolute constants.

For a fixed positive integer $J$, retain only witnesses in which every set of at most $J$ selected $a$’s is linearly independent and the same holds for the $u$’s. Under (2), choices in distinct blocks are independent. A dependence among vectors with distinct pivots is impossible. For any nonempty sum involving a central-block vector, after conditioning on the others its probability of vanishing is $O(2^{-p/2})$ by (2), for either family. A union bound over at most $O_J(t^J)$ sums shows that the retained fraction is $1-o(1)$, uniformly in the flag. Also $z$ is independent of every independent family of selected $u$’s, since all these $u$’s annihilate $F_1$.

Let $X_z$ count retained witnesses, with separate weight for each flag and each choice of indices, and put $\mu=\mathbb E X_z$. By symmetry this mean is the same for every nonzero $z$. We control pairs of witnesses according to the set of blocks on which they choose the same vertex.

## Relative positions of two flags

For a fixed flag $F$ and a uniform flag $G$ there is a relative permutation $\pi$ of $[p]$ with
$$
 \dim(F_i\cap G_j)=\#\{v\le i:\pi(v)\le j\}.
$$
Its mass is $2^{-C(\pi)}/Z_p$, where $C(\pi)$ counts pairs $i<j$ with $\pi(i)<\pi(j)$ and $Z_p=\sum_\pi 2^{-C(\pi)}$. For a direct count, choose an adapted coordinate basis for $F$. In each successive column of a basis for $G$, clear the previous pivot coordinates and take its largest remaining nonzero coordinate as the pivot. The pivot positions, in column order, are $\pi^{-1}(1),\ldots,\pi^{-1}(p)$. At pivot $v$ there is one free bit for every as-yet unused smaller coordinate. Thus the number of flags with that permutation is $2^{\binom p2-C(\pi)}$. The largest-pivot rule also gives the displayed intersection dimensions by taking linear combinations of these columns. Conditioning both flags to be good for $z$ increases expectations of nonnegative quantities by a factor at most four.

Write $d_r=\dim(F_r\cap G_r)$, $e_r=p-2r+d_r$, $x_r=d_r+e_r$. A label qualifying for both flags at $r$ requires $\pi(r)\le r$ and $\pi(r+1)>r$. The first follows because $F_r\cap G_r$ contains a vector outside $F_{r-1}$, and the second because its dual intersection contains a covector nonzero on $F_{r+1}$. Call cuts satisfying both inequalities active. Dropping the additional inverse-permutation requirements only enlarges our upper bound. The probability of a common label relative to $P_r^2$ is at most $C_0 2^{x_r}$ at an active cut and zero otherwise, since there are at most $2^{d_r+e_r}$ available pairs $(a,u)$. Take $C_0$ absolute and set $c=\log_2(M/C_0)=\gamma p+o(p)$.

For a subset $I$ of distinct active cuts, delete the rows $r,r+1$ for each $r\in I$ from $\pi$ and reduce to the relative order of its remaining images. Write $C'$ for the resulting number of increasing pairs. An increasing pair from row $r$ to any point in the southeast quadrant at cut $r$ is lost, as is a pair from any northwest point to row $r+1$. Each lost pair is counted at most twice since its starting and ending rows determine their respective cuts. Hence
$$
       \sum_{r\in I}x_r\le2(C-C').                                     \tag{3}
$$
For a specified set of deleted rows there are at most $p^{2|I|}$ choices of their images in order. Also $Z_{p-j}\le Z_p$ by inserting $j$ entries in reverse order above all the other entries at the beginning. Summing (3) with the permutation weights gives
$$
 \mathbb E_\pi\left[\mathbf1_{I\ \mathrm{active}}
            2^{\sum_{r\in I}(x_r-c)}\right]
 \le p^{2|I|}2^{-(c-p/2)|I|},                                         \tag{4}
$$
using $x_r\le p$.

Two other counts control the repetitions. Let $g$ be the number of active distinct cuts with $x_r>c$. There are $d_h e_h$ increasing pairs from the northwest to the southeast at $h$. For active $r\le s$ we also have $\pi(r)\le r\le s<\pi(s+1)$, giving the increasing pair $(r,s+1)$. Use only pairs of cuts strictly below $h$ or strictly above $h$ so these row pairs stay on one side of $h$ and are disjoint from the northwest-to-southeast count. Distinct pairs of cuts produce distinct pairs of rows. Consequently
$$
 C\ge d_h e_h+g^2/4-O(p),\qquad 4d_h e_h=x_h^2-O(1).                 \tag{5}
$$

## The overlap bounds

For two independent choices of indices, sharing a specified vertex within its block has probability $1/M$. Given equality on a prescribed set of blocks and distinct indices elsewhere, all the distinct vertex labels are independent. Normalizing the unrestricted witness pair count by the square of its mean, the contribution for each shared block is therefore bounded by $2^{x_r-c}$ at active $r$ and is zero elsewhere. This bound also controls retained pairs after a common factor $1+o(1)$ from normalization. Factors from distinct indices are at most one. In upper bounds on sums over overlaps, conditioning flags to be good costs at most four as above.

Fix a small constant $\tau>0$ with $\tau<\gamma-1/2$. When $x_h<c-\tau p$, every repeated central overlap costs at most $2^{-\tau p}$. Apply (4) to the distinct cuts and multiply by this bound for overlaps at the extra copies. After summing over choices of shared blocks, the contribution of overlaps of size at least $j$ in this region is $O(2^{-\kappa pj})$, for some $\kappa>0$ independent of $j\ge1$ and all sufficiently large $p$. Indeed each of the $i$ chosen blocks costs at most $p^{O(1)}2^{-\min(c-p/2,\tau p)}$, including the number of choices. The resulting geometric tail proves the bound.

In the remaining region $x_h\ge c-\tau p$ we have $C=\Omega(p^2)$ by (5). At a fixed permutation, sum over all shared-block sets by multiplying $1+2^{x_r-c}$ over active blocks. Its logarithm is at most
$$
 T+L(x_h-c)_++O(t),\qquad T=\sum_{r\ \mathrm{active}}(x_r-c)_+ ,
$$
where $T$ uses the distinct cuts. There is a constant $\xi>0$ such that
$$
                        T+L(x_h-c)_+\le C-\xi p^2.                     \tag{6}
$$
To verify this, take any convergent subsequence of $C/p^2$, $T/p^2$, $x_h/p$ and $g/p$, and denote their limits by $v,w,x,y$. Here $v>0$ is bounded away from zero, in fact $v\ge(\gamma-\tau)^2/4>1/16$. Equation (3) gives $w\le 2(1-\gamma)v$ because $(x_r-c)_+\le (1-c/p)x_r$ whenever $c<p$. Also $w\le y$, while (5) gives $4v\ge x^2+y^2$. On $0\le x\le1$ we have $(x-\gamma)_+\le(1-\gamma)x^2$ for $\gamma\ge1/2$. It follows that
$$
 w+\lambda(x-\gamma)_+\le2(1-\gamma)(1+2\lambda)v\le v .
$$
If $\lambda=0$ the last bound is strict because $\gamma>1/2$. For $\lambda>0$ at equality in (1), equality throughout would require $4v=x^2$, so $y=0$ and $w=0$. It would also require $w=2(1-\gamma)v>0$. Thus all subsequential limits have strict slack, yielding (6) by compactness. The same compactness argument gives uniform slack in a neighborhood of each boundary pair with $\lambda>0$, using the weaker continuous constraints $x\ge\gamma-\tau$, $w\le y$, $w\le2(1-\gamma)v$, $4v\ge x^2+y^2$. Shrinking this neighborhood keeps $\gamma>1/2$. At a boundary pair we can also quantify the increase of $\lambda$ while holding $\gamma$ fixed. If $w\le(1-\gamma)v$, the slack is at least $(1-\gamma)v$. Otherwise $y\ge w>(1-\gamma)v$ and the $y^2$ in (5) gives slack at least $\lambda(1-\gamma)^3v^2$. Since $v>1/16$, any increase of $\lambda$ by less than $\min(1/16,\lambda(1-\gamma)^2/256)$ is admissible. For example $\delta=1/7$ gives $\gamma=5/8$ and $\lambda=1/6$, permitting $t=\lceil(1+1/50000)m\rceil$. Summing (6) with weights $2^{-C}/Z_p$ over at most $p!$ permutations bounds the entire region by $2^{-\Omega(p^2)}$.

For any fixed $J$, small overlaps of $j\le J$ retained labels have the sharper bound $O_J(M^{-j})$ per specified set of shared blocks. The relevant symmetry group consists of changes of basis preserving $z$, acting on vectors and dually on covectors. A shared tuple from a retained witness has independent $a_1,\ldots,a_j$, independent $z,u_1,\ldots,u_j$, $z(a_i)=1$ and a fixed $j\times j$ matrix of values $u_i(a_l)$. All tuples with these data form one orbit. Indeed the map from their first-coordinate spans carrying corresponding $a_i$ to each other intertwines the maps to $\mathbb F_2^{j+1}$ given by $(z,u_1,\ldots,u_j)$. Extend it by choosing corresponding bases of the kernels and lifts of complements to the image of the first-coordinate spans. The resulting invertible linear map carries all the specified vectors and covectors as required.

Each such orbit has probability at least a positive constant depending only on $j$ for independent admissible pairs. There are $\gg_j 2^{(p-1)j}$ independent choices of the $a_i$ with the prescribed $z$-values. For each $u_i$ there are $2^{p-j}$ extensions of its required values on that independent family, with at most $2^{j+1}$ choices excluded by independence from earlier covectors and $z$. Divide their product by $((2^p-1)2^{p-1})^j$. Conditional on a single witness, its shared labels have a distribution invariant under the group and supported on these orbits, and hence a probability density bounded by a constant relative to the unconditioned labels. The normalized probability for two witnesses sharing those labels equals the integral of the product of their conditional shared-label densities. This proves the small-overlap bound, including the $M^{-j}$ index cost. At $j=1$ the distribution is exactly uniform conditional on eligibility $z(a)=1$, $u=b+z\ne0$. Write $q$ for the eligibility probability, the same for all nonzero $z$, with $q=1/2+o(1)$.

## Deletions chosen after sampling

Choose the fixed $J$ large enough that $2^{-\kappa pJ}=o(N^{-3})$. The small-overlap and large-overlap bounds show that the sum of normalized contributions from pairs sharing at least two indices, even with multiplicity up to $t$, is $O(p^{O_J(1)}/N^2)+o(N^{-2})$. Disjoint pairs contribute at most one and single overlaps contribute $O(t/(Mq))$, giving $X_z/\mu\to1$ in probability.

For each vertex $v$ in the used blocks let $d_v$ count the retained witnesses through $v$ and let $I_v$ indicate eligibility for $z$. Symmetry gives $\mathbb E[d_v\mid I_v=1]=\mu/(Mq)$ within each block. Every pair with exactly one shared vertex contributes once to $\sum_v d_v^2$, with total expectation at most $t\mu^2/(Mq)$ by the single-overlap computation. Hence
$$
 \frac1{\mu^2}\mathbb E\sum_v\left(d_v-\frac{\mu}{Mq}I_v\right)^2
  =\frac{\mathbb E\sum_v d_v^2}{\mu^2}-\frac{t}{Mq}
  =O(p^{O_J(1)}/N^2)+o(N^{-2}).
$$
By Cauchy–Schwarz the sum of the absolute degree errors is $o(\mu)$ in probability. For a fixed $z$, with probability tending to one, both this estimate and $X_z=(1+o(1))\mu$ hold. The error tolerances can be taken deterministic and tending to zero. Averaging over $z$ and applying Markov's inequality shows that, with probability tending to one over the host, these estimates hold for a $1-o(1)$ fraction of all nonzero $z$.

Fix such a host and any set $D$ of at most $(1-\varepsilon)N/t$ deleted vertices. By transitivity on admissible pairs, each vertex is eligible for exactly the fraction $q$ of shifts. Some good $z$ thus has at most $(q+o(1))|D|$ eligible vertices in $D$. For this $z$ the witnesses the deletion meets number at most
$$
  \sum_{v\in D}d_v\le(1+o(1))\mu |D|/M+o(\mu)
       \le (1-\varepsilon+o(1))\mu<X_z.
$$
Here unused vertices can be omitted, and $M=(1+o(1))N/t$. A remaining witness gives the promised clique. The same proof with weights in $[0,1]$ instead of deletion indicators shows that every fractional vertex cover of the blue $t$-cliques has weight at least $(1-o(1))N/t$ with probability tending to one. Indeed some good shift has eligible weight at most $(q+o(1))$ times the total weight, whereas a cover must meet the full witness weight $X_z$. The uniform weight $1/t$ on every vertex gives the matching upper bound.

In particular take a constant factor below the sample order optimizing the one-vertex-per-blue-clique alteration for the larger forbidden size $k'>t$. Its expected number of blue $k'$-cliques is then $o(N/t)$ if $k'/t$ tends to a fixed positive constant and $k'\to\infty$. Indeed relative to the optimizing order, the expected count per vertex decreases exponentially in $k'$ under any fixed proportional reduction. Markov's inequality applies, while $\log_2 N/p$ is unchanged in the limit. Every choice of one deletion per forbidden $k'$-clique therefore leaves the smaller blue $t$-clique with probability tending to one in the parameter range above. This includes the usual alteration budget. The following trimming estimate permits still larger deletions when a larger witness size is available.

## A vertex-by-vertex complementation path

Suppose a sweep from an altered coloring $G$ to its complement preserves $G$ on the unprocessed vertices and $G^c$ on the processed vertices. Allow arbitrary colors on all edges joining the two parts. Choose the processing order independently of the original labels. Split the original index set into its two processing halves. Each half, read in the original forward order, has the same iid law on $N/2+O(1)$ positions, which preserves the limiting rate $\gamma$. Apply the blue-clique theorem on each half with $t=\lceil(1+\eta)m\rceil$ for a sufficiently small $\eta>0$ at the Bradač parameters above. The conclusions hold simultaneously with probability tending to one.

At a constant proportional decrease from the larger-cap alteration’s optimizing sample size, all its chosen deletions together cost $o(N/t)$ with probability tending to one. Each half therefore still contains a blue $t$-clique of the original graph. At the sweep stage when the surviving first half has been processed, it contains a red $t$-clique and the other half still contains a blue $t$-clique. The sum of the two maximum sizes is at least $2t$, exceeding the initial cap sum $2m+O(1)$ by a quantity linear in $m$. This holds for every choice of cross-edge colors along the sweep. The final container argument below removes the independence assumption on the processing order when the two sides are internally faithful.

### Sparse edge recolorings during a sweep

The same witnesses survive adaptive changes to $o(N^2/t^2)$ edges as well as the stated vertex deletions. To see this, for each unordered pair $e$ let $d_e$ count witnesses containing both its vertices and let $m_e$ be its conditional mean given their two labels. A same-block pair has $d_e=0$. For a pair in distinct blocks, the two-label orbit bound in the small-overlap argument gives $m_e\le C_2\mu/M^2$ uniformly, since the mean conditional on the labels is the two-label witness density times $\mu/M^2$.

For fixed $z$, expand $\sum_e\mathbb E[d_e^2]$. Pairs of witnesses having exactly the edge $e$’s two vertices in common contribute at most $\mathbb E[m_e^2]$ for this $e$. Conditioning on its labels makes the two remaining vertex families independent when they choose distinct indices in every other block, which occupies a fraction $(1-1/M)^{t-2}$ of the pairs of index choices. Pairs sharing at least three indices contribute $O(p^{O_J(1)}/N^3)\mu^2$ in total, using multiplicity at most $t^2$ and choosing the fixed $J$ large enough that the large-overlap tail is $o(N^{-4})$. Thus
$$
 \sum_e \mathbb E[(d_e-m_e)^2]
       =\sum_e\bigl(\mathbb E[d_e^2]-\mathbb E[m_e^2]\bigr)
       =O(p^{O_J(1)}/N^3)\mu^2 .
$$
Cauchy–Schwarz over at most $N^2$ pairs now gives $\sum_e|d_e-m_e|=o(\mu)$ in probability. Include this estimate in the definition of a good shift $z$. Any set of $o(M^2)$ recolored edges then meets at most $o(\mu)$ witnesses, uniformly over that set. In fact the same holds with total witness loss at most $(C_2\eta+o(1))\mu$ for $\eta M^2$ recolored edges. Combining with the deletion proof gives the asserted simultaneous robustness. In the preceding sweep, the two original halves can therefore each undergo $o(N^2/t^2)$ extra internal edge changes without eliminating the linear excess in clique plus independence number.

## Trimming larger cliques

Suppose the target is $t$ and the flag estimates also hold at a larger size $T$, with $t/T\to\theta<1$. This is possible at every fixed boundary pair with $\lambda>0$ by the strict slack in (6), and in the stated diagonal regime with $\lambda=0$. For any fixed $\alpha,\beta\ge0$ satisfying
$$
                     \alpha+4\beta<1-\theta,                            \tag{7}
$$
with probability tending to one, **every** deletion of at most $\alpha N$ vertices and simultaneous recoloring of at most $\beta N^2/T$ edges leaves a blue $t$-clique. For $t/p\to1$ and fixed $1/2<\gamma<1$, condition (1) allows $T/p\to1+(2\gamma-1)/(4(1-\gamma))$. Thus in particular all deletion fractions below $(2\gamma-1)/(3-2\gamma)$ are allowed there.

Use the degree estimates for size $T$ and write $M=\lfloor N/T\rfloor$. Averaging the conditional edge degree $m_e$ over all shifts improves its bound to $(4+o(1))\mu/M^2$. Indeed for distinct blocks the two-label witness law averaged over $z$ is invariant under the full change-of-basis group. The two $a$’s are independent and the two $b$’s are independent because $z,u_1,u_2$ are independent and $b_i=z+u_i$. An orbit is determined by the $2\times2$ pairing matrix, whose diagonal is one. Writing $Q=2^p$, each orbit that occurs has unconditional probability at least
$$
 \frac{(Q-1)(Q-2)(Q/4)(Q/4-1)}{(Q-1)^2(Q/2)^2}
          =\tfrac14-o(1).
$$
Here the two first coordinates are chosen independently in the linear-algebraic sense, then their prescribed pairings leave $Q/4$ choices for each covector before excluding a repeated covector. This bounds the shift-averaged density on each orbit.

For any deletion set $D$ and changed pair set $E$, minimize the combined nonnegative bound
$$
 \frac{\mu}{Mq}|D\cap\{v:I_v=1\}|+\sum_{e\in E}m_e
$$
over good shifts. Its minimum is at most $(1+o(1))$ times its mean over all shifts. The vertex and edge degree estimates therefore give a good shift for which a uniformly chosen weighted $T$-witness has at most $(\alpha+4\beta+o(1))T$ deleted vertices and changed internal pairs in total, on average. Pick a witness at or below that average and remove its deleted vertices and one endpoint per changed internal pair. By (7) at least $t$ vertices remain. In the two-half sweep the same argument on each half permits positive constants on these two scales while keeping a linear excess in the clique-plus-independence sum, by reserving a second share of the available size margin.

For eliminating blue $t$-cliques, the edit scale is optimal up to a constant. Color the vertices independently with $t-1$ bin labels, then recolor every blue edge within a bin red. Some partition uses at most $e_{\rm blue}/(t-1)\le \binom N2/(t-1)$ changes by averaging, and every surviving blue clique uses distinct bins. This construction puts no cap on the resulting red clique number.

## Low-rank repairs require changing a positive fraction of all edges

Suppose every \(H+1\) vertices of an ordered coloring contain a blue \(K_t\). Keep any \(n>H\) vertices in their original order and change edges so that no blue \(K_t\) survives. Call the set of changed pairs \(F\). Consider any binary matrix \(E\) with zero diagonal whose strict upper triangle equals the indicator of \(F\). Its lower triangle is arbitrary. Write \(r=\operatorname{rank}_{\mathbb F_2} E\) and let \(h_2^{-1}\) be the inverse of binary entropy on \([0,1/2]\). Then \(r>0\), \(n\le 2^rH\), and
\[
 |F|\ \ge\ \sum_{u=H+1}^{n}u\,h_2^{-1}\!\left(\frac{\log_2(u/H)}{r}\right).
\]
Thus the hereditary clique assertion below also bounds the *total* edits of any repair admitting a rank constraint.

To see this, restrict to any \(u>H\) surviving vertices and let \(D\) be their largest edit degree. Scan their rows in order, adjoining a basis row at position \(p_a\) precisely when it increases the rank of the prefix. Give vertex \(j\) one bit per basis row, equal to \(E_{p_a j}\) for \(p_a\le j\) and zero otherwise. Each bit equals one at most \(D\) times, since it sees only the diagonal and forward edits. If \(i<j\) have the same bits, write row \(i\) as a linear combination of basis rows at positions at most \(i\). Each of those rows takes the same value at columns \(i,j\), so \(E_{ij}=E_{ii}=0\). Each class of identical bit vectors has at most \(H\) members, since an original blue \(K_t\) there would survive unchanged.

For a uniform vertex, the entropy of the bit vector is at least \(\log_2(u/H)\) by its largest atom. It is at most \(r h_2(\min\{D/u,1/2\})\) by subadditivity and the bounds on each bit. This gives \(u\le2^r H\) and the indicated lower bound on \(D\). Repeatedly remove a vertex of maximum edit degree in the current restriction. Each changed pair is counted at its first removed endpoint, and principal restrictions have rank at most \(r\). Summation proves the inequality for edits selected after seeing the sample.

For the ordered polarity sample the original matrix has entries \(a_i\cdot b_j\), diagonal one and rank at most \(p\). Suppose the new coloring admits a unit-diagonal binary matrix of rank at most \(s\) whose upper triangle represents its blue edges in the same order. Such a matrix precludes a red clique of more than \(s\) vertices. The sum of the two matrices is an admissible \(E\) of rank at most \(p+s\). On the hereditary event below take \(H=\lceil N^{1-\xi}\rceil-1\), keep \(n\ge\theta N\) for fixed \(\theta>0\), and let \(b=\liminf \xi\log_2 N/(p+s)>0\). For \(0<b<1\),
\[
 \liminf \frac{|F|}{\binom n2}\ \ge\ h_2^{-1}(b).
\]
Indeed, uniformly over \(\eta n\le u\le n\) for fixed \(\eta>0\), the argument of the inverse entropy is at least \(b-o(1)\). Sum over those indices and let \(\eta\downarrow0\). The same proof gives a positive bound on any retained set of size at least \(N^{1-\xi+\sigma}\) for fixed \(\sigma>0\), replacing \(\xi\) by \(\sigma\).

For example the explicit sample below has \(p=6m/7+O(1)\), \(\log_2N=(15/28+o(1))m\), and \(\xi=1/500000\) for \(t=\lceil(1+1/50000)m\rceil\). A proposed diagonal repair with a unit-diagonal certificate of rank at most \(m-1\) in the original order must change at least a fraction \(h_2^{-1}(15/(52\cdot500000))-o(1)\) of all retained pairs. Avoiding a blue \(K_m\) implies avoidance of the larger \(K_t\) used here. Edits of order \(N^2/m\) can eliminate blue cliques without the simultaneous rank condition, as in the partition construction above. The lower bound leaves open dense edits, different certification orders, and red-clique bounds established without a rank certificate.

## Dense sets prescribed in the full label space

At every parameter pair covered by the theorem, there exist constants $\nu,\sigma>0$ with the following property. Partition the positions into the $t$ consecutive blocks used in the proof. In each block $i$, prescribe **any** subset $A_i$ of the full admissible label space, of density $\rho_i\ge2^{-\nu p}$ in that space. Keep precisely the sampled vertices whose labels belong to their assigned set. With probability at least $1-\exp(-2^{\sigma p})$, the retained vertices contain a blue $t$-clique. The failure bound is uniform over the choices of these sets. Consequently, with probability tending to one it holds simultaneously for any family of at most $\exp(2^{\sigma p}/2)$ prescribed choices, allowing adaptive selection from that family. A single prescribed set of any fixed positive density is included.

Here is the density estimate on flags. For fixed $z$ let $E_z$ be the eligible label pairs, represented as $(a,u)$ with $z(a)=1$, $u(a)=0$ and $u\ne0$. Its cardinality is $2^{p-1}(2^{p-1}-1)$. For a function $f:E_z\to[0,1]$ write $d_F$ for its mean on the single qualifying shell (2) at rank $r$. Under the uniform law on good flags,
$$
 \mathbb E d_F=\mathbb E_{E_z} f,\qquad
 \operatorname{Var}(d_F)=O(2^{-r}+2^{-(p-r)}+2^{-p/2}).                 \tag{8}
$$
The mean follows by transitivity on $E_z$. To compute the second moment, select a pair of independent labels from the same flag shell. Except with probability $O(2^{-r}+2^{-(p-r)})$, the two $a$’s are independent and the two $u$’s are independent. They satisfy $u_i(a_j)=0$ for both cross pairs as well as both diagonals, and $z,u_1,u_2$ are independent. The generic pairs form a single orbit by the prior orbit argument. For comparison, under two iid uniform labels in $E_z$ the failures of these two independence conditions or of independence with $z$ have probability $O(2^{-p})$. Indeed $a$ is uniform on $z(a)=1$ and $u$ is uniform on the covectors other than $0,z$.

For two iid eligible labels, the indicator that both cross evaluations vanish is
$$
 \tfrac14(1+(-1)^{u(a')})(1+(-1)^{u'(a)}).
$$
Each nonconstant character term has average $O(2^{-p/2})$ even after multiplication by $f(a,u)f(a',u')$. For the first term sum out $a$ and $u'$ on their eligible fibers. The two resulting vectors have Euclidean norms at most $2^{3p/2}$ and the remaining Hadamard matrix has operator norm $2^{p/2}$. Divide by $|E_z|^2\asymp2^{4p}$. The second single-character term has the same bound. The product character is a Hadamard matrix on the full $2p$-dimensional joint space, with operator norm $2^p$, and the two uncontracted vectors have norms at most $2^p$. These norm identities follow by summing a nonconstant binary character to zero. Taking $f=1$ also gives probability $1/4+O(2^{-p/2})$ for the two cross conditions. It follows that the expectation of the product of the two $f$ values on the generic orbit equals $(\mathbb E_{E_z}f)^2+O(2^{-p/2})$. This proves (8).

Choose small constants $a>0$, $b>0$ and then $\nu>0$ with $2\nu<a$. In the flag schedule omit the at most $2\lceil ap\rceil$ distinct ranks nearest the ends, moving their blocks to the central rank. Take $2^{bp+O(1)}$ independent batches within each chronological block. Each batch consists of its portion from every block, so the forward order between blocks is preserved. Choose the constants small enough that the strict slack in the overlap estimates persists on increasing the limiting central multiplicity from $\lambda$ to $\lambda+2a$ and reducing $\gamma$ by $b+2\nu$. This is possible also at equality in (1), by (6). For $\lambda=0$ it follows directly from $2(1-\gamma)<1$.

Some $z$ makes all $A_i$ have relative density $(1+o(p^{-2}))\rho_i$ in $E_z$. To see this, for a uniform covector $z$ the variables $\mathbf 1_{z(v)=1}$ are pairwise independent over distinct nonzero vectors $v$. In the full admissible uniform law each first coordinate has mass at most $1/(2^p-1)$. The full mass of $A_i$ satisfying $z(a)=1$ therefore has mean $\rho_i/2$ and variance $O(2^{-p})$. Removing labels with $b=z$ costs at most $1/(2^p-1)$. Chebyshev and a union bound over $t=O(p)$ give the claimed choice, since $\nu$ can be chosen less than $1/2$.

For that shift apply (8) to each eligibility indicator $\mathbf 1_{A_i}$ at its prescribed interior rank. Every shell mean differs from its mean on $E_z$ by at most $\rho_i/p^2$ simultaneously on a $1-o(1)$ fraction of good flags, again by Chebyshev since $2\nu<a$. Restrict to these flags. In the first moment the flag weight is proportional to the product of its $t$ qualifying densities. These weights differ by a ratio $1+o(1)$ across the retained flags. For the second moment, first draw two flags independently under these normalized weights. Disjoint index sets give a contribution at most one. Each shared block costs at most a factor $O(\rho_i^{-2})$ beyond its earlier overlap estimate, since both individual success probabilities gained factors at least $(1-o(1))\rho_i$ while the common success probability did not increase. Thus its parameter $c$ is reduced by at most $2\nu p+O(1)$ beyond the reduction for the batch size. The expected contributions from nonempty overlaps are still $o(1)$ by (4)–(6). For this existence claim the extra truncation to independent small subfamilies is unnecessary. The comparison of the flag-pair law with its unrestricted law on good flags costs a bounded factor on those nonnegative overlap terms. The second moment proves a clique with probability at least $1/2$ in each independent batch for all large $p$. This gives the announced failure bound for any $\sigma<b$.

As a concrete adaptive family, this covers every affine flat of codimension at most $\nu p/2$ in the full joint label space, after decreasing $\nu$ if needed. To check the required density, write its $r$ equations as $f_i(a)+b(v_i)=s_i$ and choose a direct sum $V=E\oplus W$ with $\dim E\le2r$, all $v_i\in E$ and every $f_i$ zero on $W$. Such an $E$ is obtained by extending the $v_i$ with vectors mapping onto the joint image of the $f_i$, and $W$ can then be chosen in their common kernel. The equations involve only the vector and covector coordinates on $E$ and remain $r$ independent equations there. Over the uniform law on all pairs these equations have probability $2^{-r}$. Given any satisfying $E$-coordinates, admissibility prescribes one dot-product bit between the independent remaining $W$-coordinates. Each bit has probability $(1\pm2^{-\dim W})/2$. Hence the flat has density $(1+o(1))2^{-r}$ among admissible labels. The number of affine flats is at most $2^{O(p^2)}$, far within the simultaneous bound.

An unrestricted retained-subset statement for *all* polynomial fractions is false. For $t/p\to1+\lambda$ the exact uniform count, or Bradač's rank-history upper estimate, gives blue probability at most $2^{-pt+p^2/2+o(p^2)}$ on prescribed positions. Thus even the first $\lfloor N^\omega\rfloor$ positions contain no blue $t$-clique with probability tending to one when $\omega\gamma<1-1/(2(1+\lambda))$, by the first moment. The next argument gives a complementary range of exponents where even choices made after seeing the sample must contain a blue clique. [Uniform count](./ORDERED_POLARITY.md) · [Bradač's Lemma 3.1](https://arxiv.org/html/2605.28793v3#S3)

## A blue clique in every polynomially dense retained set

Under the same $(\lambda,\gamma)$ hypotheses as the main theorem, there is $\xi>0$ such that, with probability tending to one, **every subset of at least $N^{1-\xi}$ sampled vertices contains a blue $t$-clique**. This includes subsets selected after examining all labels and their ordering. In particular, in the complementation sweep at the Bradač parameters, even a processing order chosen using the labels incurs the linear excess. At a stage with two linear-sized sides, both sides contain an original blue $\lceil(1+\eta)m\rceil$-clique by applying this theorem at the larger admissible size. At every stage, at least the larger side already supplies a monochromatic clique of that size after the switch. The assertion about both sides here assumes each side keeps its own original or complemented internal edges.

To prove the hereditary assertion, write $Q=|\Omega|=(2^p-1)2^{p-1}$ for the full admissible label count. Fix $a>0$ small and $\gamma_0<\gamma$ close enough to $\gamma$ that the strict overlap estimates persist on raising the central multiplicity to $\lambda+2a$ and lowering the exponential rate to $\gamma_0$. Then fix $e>0$ small enough for the same estimates at $\gamma_0-2e$ and for $2e<a$, $3e<\gamma_0$, $2e<\gamma-\gamma_0$. Put $\rho=2^{-ep}$, $B=\lceil4t/\rho\rceil$, and $s=2^{\gamma_0 p}/Q$.

Take the finite universe $\mathcal V=[B]\times\Omega$. Make a $t$-uniform hypergraph on it with an edge for every choice of one label in each of any $t$ distinct bins that forms a blue clique in increasing bin order. For every $C\subseteq\mathcal V$ with $|C|\ge\rho BQ$, at least $\rho B/2\ge t$ bins have label density at least $\rho/2$. Select any $t$ of them in increasing order. We construct a probability law on a random hyperedge $R\subset C$ such that
$$
    s|C|\sum_{\substack{L\subseteq\mathcal V\\|L|\ge2}}
                      s^{-|L|}\Pr(L\subseteq R)^2=o(1),                  \tag{9}
$$
uniformly in $C$. Here $L$ denotes an arbitrary set of labelled bin elements.

Use the dense-set proof on these selected bins, trimming the extreme ranks with the fixed $a$. It gives a **single** shift $z$ simultaneously for all their label predicates and a $1-o(1)$ fraction of its good flags whose shell densities agree with the corresponding eligible densities to relative error $O(p^{-2})$. This conclusion was uniform in the densities down to $\rho/2$, by using $2e<a$. Draw a flag in this latter family with weight proportional to the product of its shell densities, then draw one independent uniform permitted point in each qualifying shell. Condition the resulting full witness to have independent projections on every subfamily of at most $J$ points, for a constant $J$ to be chosen. This means the two families $a_i$ and $u_i=b_i+z$ as in (2). The conditional success probability is $1-o(1)$ uniformly in the flag. Indeed a dependence among distinct pivots is impossible, while a sum involving a central repeated rank has probability $O(2^{-p/2}/\rho)$ of vanishing after the other points are fixed. A union bound over $O_J(t^J)$ sums suffices. Flag weights before conditioning are within a $1+o(1)$ ratio of one another, and the additional conditioning preserves this comparison uniformly. All weights may equivalently be compared to uniform weights on all $z$-good flags on the nonnegative estimates below, up to a bounded factor. Write $P_I(x)$ for the marginal of the resulting edge law at a given set $I$ of $j$ occupied bins, evaluated on the ordered $j$-tuple of labels $x$.

For fixed $j\le J$, we have $\sup_x P_I(x)\le C_J(4/\rho)^j Q^{-j}$. To see this, for a fixed flag removal of each selected bin predicate increases a marginal probability denominator by a factor at most $4/\rho$ when comparing the restricted law to the unrestricted shell law. More explicitly, the density of each restricted draw relative to its original uniform shell is at most $4/\rho$. The regularity conditioning costs another bounded factor. Thus on regular tuples the marginal is bounded by $O((4/\rho)^j)$ times that of the original draws over uniform good flags. The latter distribution is invariant under the stabilizer of $z$. Each regular orbit has unconditional iid probability at least a constant depending only on $J$, by the count after (6), so its pointwise probability is $O_J(Q^{-j})$. On irregular tuples $P_I=0$. Since $\sum_x P_I(x)^2\le\sup_x P_I(x)$, the total contribution to the sum in (9) for this size is at most
$$
                 \binom tj C_J\left(\frac{4}{\rho 2^{\gamma_0p}}\right)^j.
$$

For all $j$ the squared marginal sum is the collision probability on these bins in two independent draws of $R$. Given flags $F,G$, two unrestricted draws in a shared rank-$r$ bin coincide with probability at most $C_0 2^{x_r}/Q$, and with probability zero when the cut is inactive. This follows either by counting the common shell labels or by dividing the common-label-to-$P_r^2$ ratio in the overlap proof by $Q$. Restricting both shell draws to their bin predicates costs at most $(4/\rho)^2$ per shared bin. The full regularity conditioning costs a bounded factor for the pair, uniformly in the flags. Hence the sum of $s^{-j}\sum_x P_I(x)^2$ over all $I$ of size at least $J$ obeys the overlap estimates (4)–(6) with $c=(\gamma_0-2e)p-O(1)$ and $L/p\to\lambda+2a$. It is at most $O(2^{-\kappa pJ})+2^{-\Omega(p^2)}$, for a fixed $\kappa>0$ independent of the constant $J$. Here the surviving distinct ranks are a subset of the old distinct cuts, so (3) and (5) continue to apply to their active subset. The proof of (6) uses the available strict slack at the shifted parameters. In (5), count only active cuts retained in this schedule.

Choose $J$ with $\kappa J>\gamma_0+2e$. Since $s|C|\le sBQ=B2^{\gamma_0p}$, the large-size contribution to (9) tends to zero. The small-size bound multiplied by this factor tends to zero already at $j=2$ by $3e<\gamma_0$, and decreases exponentially for higher fixed $j$. This proves (9).

Apply Campos and Samotij’s Theorem A to the hypergraph on $\mathcal V$, with uniformity $t$ and parameter $s\le 1/(8t^2)$. Every independent set lies in a container $C$ indexed by a fingerprint of at most $8t^2s|\mathcal V|$ elements. Each such $C$ admits a family $\mathcal G$ of sets of size at least two such that every hyperedge in $C$ contains a member of $\mathcal G$ and $\sum_{L\in\mathcal G}s^{|L|}\le s|C|$. If $|C|\ge\rho BQ$, choose the law in (9). Cauchy–Schwarz would give
$$
 1\le\sum_{L\in\mathcal G}\Pr(L\subseteq R)
      \le\left(\sum_{L\in\mathcal G}s^{|L|}\right)^{1/2}
         \left(\sum_{|L|\ge2}s^{-|L|}\Pr(L\subseteq R)^2\right)^{1/2}
      =o(1).
$$
Thus each container has size less than $\rho BQ$. [Campos and Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S1)

Assign the original $N$ iid positions to $B$ consecutive bins with sizes differing by at most one. This assignment is deterministic. The number of containers has natural logarithm at most $O(t^2sBQ\log(BQ))=p^{O(1)}2^{(\gamma_0+e)p}=o(\rho N)$ by the fingerprint bound. For each fixed container the number of sampled positions whose labelled bin element it contains is a sum of independent indicators with mean at most $\lceil N/B\rceil |C|/Q\le\rho(N+B)$. Here $B=o(N)$. A Chernoff bound and a union bound show, with failure probability $\exp(-\Omega(\rho N))$, that all containers contain fewer than $3\rho N$ sampled positions. If a subset of sampled vertices contains no blue $t$-clique, its set of labelled bin elements is independent in the hypergraph. Indeed any hyperedge would choose distinct bins, so the corresponding actual sample positions give a clique in forward order. This is valid even if labels repeat inside a bin. The subset therefore has fewer than $3\rho N$ positions. Taking, for example, $\xi=e/(2\gamma)$ proves the theorem. The prefix first-moment obstruction above bounds how far this polynomial-density assertion can extend.

For an explicit instance, take $\delta=1/7$, $\gamma=5/8$, $\log_2 N/m\to15/28$ and $t=\lceil(1+1/50000)m\rceil$. Choose $a=1/100000$, $\gamma_0=\gamma-1/20000$ and $e=1/400000$. The effective parameters in the overlap proof are $g=\gamma_0-2e=124989/200000$ and $l=16671/100000$, including the oversized target and the ranks moved to the center. To verify strict slack directly, write $D=2(1-g)(1+2l)-1=1058381/5000000000<3/10000$. If $w\le(1-g)v$, the normalized overlap exponent is at most $(1+D-(1-g))v<v$. Otherwise $y>(1-g)v$, and it is at most $(1+D)v-l(1-g)^3v^2<v$ since $v>1/16$ and $l(1-g)^3/16\ge9/16384>3/10000$. Thus the constants throughout the transference proof are admissible. With probability tending to one, **every subset of size at least $N^{1-1/500000}$ contains a blue clique of size $\lceil(1+1/50000)m\rceil$** in this sample.

## All vertex orders on the same sample

Under the same parameter hypotheses, with probability tending to one, **every order on every retained subset of size at least \(N^{1-\xi}\)** has a forward blue \(K_t\). The order may use all the labels. In the explicit example one can keep \(\xi=1/500000\) and the same oversized target. More generally, one may prescribe \(t\) disjoint groups of sampled indices of size at least \(3\rho N\) each, chosen after sampling and listed in any order. There is a choice of one vertex per group with \(b_j(a_i)=1\) for every earlier group \(i\) and later group \(j\). Here \(\rho=2^{-ep}\) with the \(e\) already chosen for (9).

Use exactly \(t\) bins and make a hypergraph on \([t]\times\Omega\), with one edge for every transversal that is blue in bin order. If \(C\) has density at least \(\rho\) in **each** bin, it admits the edge law (9). To verify the transfer directly, embed the \(t\) bins first in the earlier \(B\)-bin universe and fill its other bins with all of \(\Omega\). The enlarged set has size at least \(\rho BQ\). In the proof of (9) select the original \(t\) dense bins. Its law is supported on those bins, so the collision sum is the same, and shrinking the outside factor \(s|C|\) preserves the inequality. Thus, by Theorem A and the Cauchy–Schwarz covering argument above, **each container has a bin containing fewer than \(\rho Q\) labels**. The container and its least such bin are determined by a set of at most \(8t^3sQ\) binned labels. The logarithm of the number of possible containers is at most \(p^{O(1)}2^{\gamma_0p}=o(\rho N)\). [Campos and Samotij, Theorem A](https://arxiv.org/html/2408.06617v2#S1)

For each container let \(D\subset\Omega\) be the labels in that chosen bin. Among the entire \(N\)-point iid sample the mean number in \(D\) is at most \(\rho N\). Chernoff and a union bound show that, with failure probability \(\exp(-\Omega(\rho N))\), every such \(D\) holds fewer than \(3\rho N\) sampled positions. If prescribed disjoint groups had no transversal, their binned label sets would form an independent set, hence lie in a container. Even the whole sample could not supply that container's deficient group. Splitting any proposed order into \(t\) consecutive groups proves the theorem when the retained size is at least \(t\lceil3\rho N\rceil\). This is below \(N^{1-\xi}\) for \(\xi=e/(2\gamma)\) at large \(p\). The argument counts positions and also covers repeated labels.

Consequently, in the low-rank repair bound above, the starting order may itself be chosen adaptively from the entire sample. Once it has been chosen, the two rank certificates in that argument use this common order.

### The largest set blue under every order

For \(1/2<\gamma<1\) with \(\log_2N/p\to\gamma\), the largest set of vertices whose internal pairs are blue under **every** ordering has size
\[
 \left(\frac{1}{4(1-\gamma)}+o(1)\right)p
\]
with probability tending to one. At \(\gamma=5/8\) this is asymptotic to \(2p/3\), even though every order has a blue clique larger than \(p\) in the explicit example. The larger clique can depend on the order.

For the upper bound a bidirected blue clique lies in a set
\[
 \{(a,b):a\in W,\ f(a)=1,\ b|_W=f\}
\]
where \(W\) is the span of its first coordinates and \(f\) is the common restriction of its second coordinates. Every second coordinate agrees on the spanning vectors because both directions of each pair and the diagonals give one. Conversely, any labels in such a set form a bidirected clique. Each set has exactly \(2^{p-1}\) elements, hence uniform mass \(P=1/(2^p-1)\). There are at most \(2^{p^2/4+O(p)}\) choices of \(W,f\), by the binary Gaussian binomial bound. The probability any set contains at least \(a\) sample points is at most \(2^{p^2/4+O(p)}\binom Na P^a\). This tends to zero at \(a/p>1/[4(1-\gamma)]\) bounded away from equality.

For the lower bound fix a nonzero covector \(z\) and use the sets at dimension \(r=\lfloor p/2\rfloor\) with \(f=z|_W\ne0\). The conditioning on this nonvanishing has probability bounded below by a constant. For independent uniform \(r\)-spaces \(W,W'\), the probability that \(\dim(W\cap W')=u\) is \(O(2^{-u^2})\), also after this conditioning. Indeed a prescribed \(u\)-space lies in a uniform \(r\)-space with probability at most \(O(2^{-u(p-r)})\), and \(W\) contains \(O(2^{u(r-u)})\) such spaces. Given the two spaces, the joint cell mass divided by \(P^2\) is \(O(2^{2u})\). The first coordinate in their intersection has at most \(2^u\) choices and the second has \(2^{p-2r+u}\) choices by its restriction to \(W+W'\).

Fix \(a=\lfloor cp\rfloor\) with \(0<c<1/[4(1-\gamma)]\). Split the sample into \(a\) bins of \(M=\lfloor N/a\rfloor\) positions. Count choices of a space and one position from each bin lying in its cell. In the second moment divided by the squared mean, disjoint position choices contribute at most one. Choices sharing \(j\ge1\) positions contribute at most
\[
 \binom aj M^{-j}\sum_{u=0}^r O(2^{-u^2})\,(O(2^{2u}))^j.
\]
For \(j\le r\), the exponent \(-u^2+2uj\) is at most \(j^2\). This gives \(2^{-(\gamma-1/2-o(1))pj}\) including polynomial factors. For \(j>r\), it is maximized at \(u=r\). The exponent including the bin cost is at most \(-p^2/4+(1-\gamma)pj+o(p^2)\), uniformly negative by a fixed multiple of \(p^2\). Summing shows that the variance divided by the squared mean tends to zero. The resulting occupied cell supplies the claimed lower bound.

## How rare an exceptional reorderable sample must be

Let \(\mathcal A\) be the event that all \(N\) iid labels can be put in some order avoiding a forward blue \(K_t\). With \(1/2<\gamma<1\) and the parameters above,
\[
 \Pr(\mathcal A)\ \le\ 2^{-(e-o(1))pN}.
\]
This estimate also bounds the fraction of all \(N\)-tuples that admit any successful order. To prove it, take such an order on \(\ell\ge2t\) positions. Partition it into \(t\) consecutive parts of nearly equal size. Its independent set in the transversal hypergraph fits a container. At least \(\lfloor\ell/t\rfloor\ge\ell/(2t)\) positions, namely the deficient part, have labels in its set \(D\). Remove those positions. Avoidance persists on the remaining order, so the process repeats. After \(O(t\log N)\) removals fewer than \(2t\) positions remain. Add their labels as singletons. The entire tuple now takes values in one union \(U\subset\Omega\) of density at most \(O(t\log N)\rho+2t/Q=2^{-(e-o(1))p}\).

The logarithm of the number of possible unions is at most \(O(t\log N)p^{O(1)}2^{\gamma_0p}+O(t\log Q)=o(N)\). For each fixed union the iid probability that all positions lie in it is \((|U|/Q)^N\). Summing proves the estimate without enumerating permutations. In particular, any sampling law supported on successful tuples has joint Shannon entropy at most \(N\log_2 Q-(e-o(1))pN\) bits.

More generally let a sampler use an arbitrary joint law on the \(N\) admissible pairs and let \(d=N\log_2 Q-H\), where \(H\) is its joint entropy in bits. If it produces a successfully orderable sample with probability \(w\), split the entropy according to success. The binary indicator costs at most one bit, and on success there are at most \(Q^N2^{-(e-o(1))pN}\) tuples. Hence \(w(e-o(1))pN\le d+1\). In particular any sampler with \(d=o(pN)\), including one choosing later labels conditionally on earlier ones, still has success probability tending to zero.

There is also stability under changes to the labels. Use fixed dual bases and regard each admissible pair as \(2p\) bits. If a full input can be changed into a successfully orderable admissible tuple with at most \(2\delta pN\) bit changes in total, it lies in a Hamming ball about such a tuple. For \(0\le\delta<1/2\), each ball contains at most \(2^{2pN h_2(\delta)}\) strings. Counting centers as above and dividing by \(Q^N\) bounds the probability by
\[
 2^{-[e-2h_2(\delta)-o(1)]pN}.
\]
In particular, when \(2h_2(\delta)<e\), with probability tending to one a successful repair needs more than that budget.

For simultaneous deletion and relabelling, enlarge each sparse set \(D\) by Hamming radius \(2\delta p\) inside \(\Omega\). Its density is at most \(2^{-[e-2h_2(\delta)]p}\). If \(2h_2(\delta)<e/2\), the same Chernoff argument bounds the number of original positions in every enlarged set by \(3N2^{-ep/2}\) with probability tending to one. Thus every order of any \(N^{1-\xi'}\) positions still contains a blue \(K_t\) after each retained label is changed in at most \(2\delta p\) bits, for any fixed \(0<\xi'<e/(2\gamma)\). The changed labels must be admissible. Changes and retained positions can depend on all the input labels.

**Diagonal consequence.** Set \(k=p+1\), and allow arbitrary vertex orders and retention of \(N^{1-o(1)}\) positions. The largest exponential base attainable with probability tending to one in this iid binary polarity model is exactly \(\sqrt2\), even allowing \(o(p)\) bit changes per retained label. For the lower bound, at \(N=\lfloor2^{p/2}\rfloor\) use the original order. The exact count gives blue probability at most \(2^{-\binom{k}{2}+O((\log k)^2)}\) on specified positions. The expected number of blue \(K_k\)'s is at most \(2^{O((\log k)^2)}/k!=o(1)\). Every red clique has size at most \(p\) by the unit diagonal and triangular rank certificate. [Uniform count](ORDERED_POLARITY.md#the-exact-uniform-count)

For the upper bound, take any fixed \(\gamma>1/2\) with \(N=2^{(\gamma+o(1))p}\). When \(\gamma<1\) apply the preceding theorem with \(t=p+1\). For \(\gamma\ge1\), split the input into balanced batches of order \(2^{(\gamma_1+o(1))p}\) for a fixed \(1/2<\gamma_1<1\). The exponential tail in the sparse-bin argument dominates the number \(2^{O(p)}\) of batches. Any retention of \(N^{1-o(1)}\) positions retains a fraction \(2^{-o(p)}\) of at least one batch. Restrict the chosen order and corrected labels to that batch to obtain the same contradiction. This identifies the threshold for the specified random construction. The existence and value of the unrestricted diagonal Ramsey limit remain open.

There is an explicit loss on the diagonal. Write \(\gamma=1/2+\varepsilon\), with fixed \(0<\varepsilon<1/2\). For the full-sample success event and the largest reorderable blue-\(K_{p+1}\)-free subset size \(L_p\),
\[
 \limsup_{p\to\infty}\frac{\log_2\Pr(\mathcal A)}{pN}\le-\varepsilon/8,
 \qquad
 \Pr\!\left(L_p\ge 2^{(1/2+7\varepsilon/8+\eta)p}\right)\longrightarrow0
 \quad(\eta>0).
\]
To verify the constants, take any \(0<e<\varepsilon/8\), set \(a=\varepsilon/4\) and \(\gamma_0=\gamma-\varepsilon/4\). The dense-bin hypotheses \(2e<a\), \(3e<\gamma_0\) and \(2e<\gamma-\gamma_0\) hold. After trimming the extreme ranks, the overlap estimates use \(g=\gamma_0-2e>1/2+\varepsilon/2\) and \(l=2a=\varepsilon/2\). Their strict inequality is immediate from \(2(1-g)(1+2l)<(1-\varepsilon)(1+\varepsilon)<1\). The concentration and small-overlap estimates therefore apply for this fixed \(e\). The peeling estimate gives the first bound upon taking \(e\uparrow\varepsilon/8\). The thin-bin estimate gives \(L_p<t\lceil3N2^{-ep}\rceil\) with probability tending to one, yielding the second. In particular a joint sampler succeeding with probability tending to one at this rate must have entropy deficit at least \((\varepsilon/8-o(1))pN\) bits.

## Edge changes with independently chosen input and output orders

Keep the parameter range and \(e,\gamma_0\) of the sparse-bin result. There are \(\zeta,\delta>0\) such that, with probability tending to one, the following holds simultaneously on every \(m\)-point subset of the original sample with \(m\ge N^{1-\zeta}\). Choose **any input order** in which to evaluate the original labels. If an output coloring avoids a blue \(K_t\) and its blue edges are encoded by the forward entries of a unit-diagonal binary matrix of rank at most \(p\) in **any output order**, it differs from the input coloring on more than \(\delta m^2\) unordered pairs. Both orders and the output matrix may depend on the input. The representation requires equality of the forward entries with the blue-edge indicators.

Here are sufficient parameter choices:
\[
 (1-\zeta)\gamma>\gamma_0,\qquad
 4\zeta\gamma+2h_2(64\delta)<e,\qquad
 \zeta\gamma<1,\quad 0<64\delta<1/2.
\]
For the numerical instance above one may take \(\zeta=1/2000000\), \(\delta=2^{-32}\). Indeed \(4\zeta\gamma=1.25\cdot10^{-6}\) and \(2h_2(2^{-26})\le56\cdot2^{-26}<0.84\cdot10^{-6}\). Their sum is below \(e=2.5\cdot10^{-6}\).

**Finding vertices that determine most coordinates.** Set \(m_0=\lceil N^{1-\zeta}\rceil\) and \(d=\lceil\log_2(64N/m_0)\rceil\). With probability tending to one, every linear subspace of codimension \(d\) contains fewer than \(m_0/16\) of the original first coordinates, and likewise for the second coordinates. Each projection of an admissible uniform pair is uniform on nonzero vectors, so the mean is at most \(N2^{-d}\le m_0/64\). A Chernoff bound applies independently across positions. The number of subspaces in either coordinate space is at most \(2^{O(p^2)}\).

Suppose there is a successful edit of at most \(\delta m^2\) pairs. Set aside vertices with edit degree greater than \(32\delta m\), at most \(m/16\) by the degree sum. Among the first \(\lfloor m/4\rfloor\) vertices of the input order, the remaining first coordinates span at least \(p-d\) dimensions. Otherwise they would lie in a codimension-\(d\) subspace holding more than \(m_0/16\) positions. Choose \(p-d\) of them with independent first coordinates. Similarly take \(p-d\) vertices from the last quarter with independent second coordinates and low edit degree. Call these vertices the anchors. The middle group, including any vertices set aside there, has size \(l=m-2\lfloor m/4\rfloor\ge m/2\). The total number of changed pairs from anchors to the middle is at most \(64\delta pm\).

**Counting what the output reveals.** Factor the output matrix over \(\mathbb F_2\), padding its factors to dimension \(p\). The unit diagonal gives admissible pairs. By the peeling argument its \(m\) output labels all belong to some \(U\) in the same deterministic family, of density at most \(2^{-(e-o(1))p}\). That construction works for every length at most \(N\), and the logarithm of the number of such unions is \(p^{O(1)}2^{\gamma_0p}=o(m_0)\).

Fix the selected indices, their division into early, middle and late groups, the anchor indices, and their original labels. For each middle vertex specify its output label in \(U\) and its slot among the anchors in the output order. Once the output labels and relative order of the anchors are specified, this determines its output edges to all of them. Correct the bits for the changed pairs. The original edge bits to early anchors determine the middle vertex's second coordinate up to at most \(2^d\) possibilities. Those to late anchors similarly determine its first coordinate. These recovery statements use only the early and late groups in the input order. Thus no ordering of the middle group has to be transmitted.

The correction patterns can be padded to \(2pl\) bits. At most \(64\delta pm\le128\delta pl\) are nonzero, so there are at most \(2^{2plh_2(64\delta)}\) patterns. Relative to the \(Q^l\) equiprobable original middle tuples, the choices of output labels save \((e-o(1))pl\) bits. Specifying the remaining possibilities for the two original coordinates costs at most \(2dl\) bits. The slots cost \(O(l\log p)\), and all anchor identities, output labels and relative orders cost \(O(p\log N+p^2)\). For the probability bound we fix the anchor indices and condition only on their input labels. The middle labels then remain iid. The simultaneous subspace event was used to guarantee the existence of good anchors.

Finally sum over \(m\), choices of \(m\) input indices and partitions into three groups. The selection costs at most \(m\log_2(\mathrm e N/m)\le2l[\zeta\log_2N+O(1)]\) bits, the partition costs \(O(m)\), and \(d\le\zeta\log_2 N+O(1)\). Even after these choices, the base-two logarithm of the probability for each size is at most
\[
 -[e-4\zeta\gamma-2h_2(64\delta)-o(1)]pl
\]
for witnesses with the required anchor spans. It tends to minus infinity uniformly fast enough to sum over all \(m\ge m_0\). Together with the subspace event this proves the assertion. For \(t=p+1\) it excludes a sparse repair to any coloring of this rank and dimension that would improve the diagonal exponent on a typical sample. It leaves open other dimensions and other representations of a Ramsey coloring.
