# Adversarial recoloring with a linear polarity rank deficit

Fix $0<\varepsilon\le1/8$ and $0<\kappa<1$. Let $p=k-D$, where $D$ is a nonnegative integer with
$$
D\le (1-\kappa)\varepsilon k/3 .
$$
Sample $N\ge2^{(1/2+\varepsilon)k}$ independent labels in the ordered binary polarity model in dimension $p$. Thus $a$ is uniform nonzero, $b$ is uniform subject to $b(a)=1$, and for $i<j$ the original edge is red if $b_j(a_i)=0$ and blue otherwise.

Put
$$
M=\left\lceil2^{(1/2+(1-\kappa/2)\varepsilon)k}\right\rceil,
\qquad
B=\left\lfloor\frac{\lfloor N/(D+1)\rfloor}{M}\right\rfloor.
$$
With probability tending to one, simultaneously for every deletion of at most $\lfloor B/8\rfloor$ vertices and every choice of blue edges to recolor red, the resulting graph contains a monochromatic $K_k$. The choices may depend on the entire labeled graph. In particular, the allowed number of deletions grows exponentially in $k$. This strengthens the single-deficit adversarial result by iterating its anchor gadget in fresh intervals. [Single-deficit result](POLARITY_PIVOTAL_EDGES.md)

## A common structure in every quotient

Partition the ordered positions into $D+1$ consecutive intervals of length $\lfloor N/(D+1)\rfloor$, ignoring any remainder. Each interval contains $B$ consecutive packages of $M$ positions. For a fixed subspace $W$ of dimension $r\le3D$, in each package retain labels with
$$
a\notin W,\qquad b|_W=0 .
$$
Their probability is
$$
2^{-r}\frac{2^p-2^r}{2^p-1}\ge2^{-r}/2.
$$
Conditional on the retention indicators, their projections are independent with the original polarity law in dimension $P=p-r$. All their original mutual edge colors are determined by these projections. The expected number of retained labels per package is at least $M2^{-3D}/2$, which is at least $2^{(1/2+\kappa\varepsilon/2)k}/2$. Therefore, with probability $1-o(1)$ uniformly in $W$, a package supplies $2k+1$ consecutive filtered bins of length
$$
L=\left\lfloor2^{(1/2+\kappa\varepsilon/4)k}\right\rfloor .
$$
Take the first $(2k+1)L$ retained positions and use alternating bins for a blue transversal, with a fresh gap before the first bin and between successive bins. Conditional on the retention indicators, the projected labels in all these bins and gaps are independent. The quotient dimension satisfies
$$
(1-4\varepsilon/3)k\le P\le k.
$$

## A blue transversal with witnesses for every edge

Fix a nonzero functional $z$ on the quotient and retain blue-bin first labels with $z(a)=1$. Put $u=b+z$, so $u(a)=0$ and an edge between two such vertices is blue precisely when the later $u$ annihilates the earlier $a$. Write
$$
\theta=\kappa\varepsilon/16,\qquad
d=k-P+\lceil\theta k\rceil .
$$
We have $1\le d<k/2$ for all sufficiently large $k$. Use the first $2d$ blue bins in pairs: after $j$ selections, with current blue-prefix span $V_j$ of rank $j$, further require $a\notin V_j$ and $u|_{V_j}=0$. Each label qualifies with probability at least $2^{-j}/4$. The eligible first projections in each bin are uniform on the same support of size at most $2^{P-j}$. For $j=0$ the support is the affine hyperplane $z(a)=1$. For $j>0$ each coset has the same number of lifts reading one under $z$, since the span already contains such a vector.

With high probability each of the two bins has at least $L2^{-j}/8$ eligible vertices. Look for equal first projections across the two bins. Conditional on the qualification indicators the equality-pair count has variance at most its mean, since two indicators sharing one position are independent for uniform projections. Its mean is at least a constant times $L^2 2^{-P-j}$, which grows exponentially uniformly in $j<d$ by $P+j\le k+\theta k+1$. Thus a union bound over steps gives all the pairs with probability $1-o(1)$. Each pair has a blue internal edge, sees the earlier pairs in blue, and raises the span rank by one. [Birthday and quotient calculations](NOISY_ORDERED_POLARITY.md#large-dimensions-and-the-birthday-step)

In each remaining bin use the final blue-prefix filter and take the first $U=\lfloor L2^{-d}/8\rfloor$ qualifying projections. All bins supply these independently with probability tending to one. The projected law has zero diagonal in dimension $P-d$, and the number of bins is $t=k-2d$. We have $(P-d)-t\ge\theta k$ and $\log_2 U\ge t/2+(\kappa\varepsilon/4)k-O(1)$. The certified zero-diagonal second moment therefore gives a blue transversal. More explicitly, a fixed choice of one vertex per bin is certified with probability $(1-o(1))2^{-\binom t2}$ and choices sharing $s$ positions have normalized joint probability at most $(1+o(1))2^{\binom s2}$. For two independent uniform choices the probability of agreeing on $s$ prescribed bins is $U^{-s}$, so the normalized variance is at most
$$
(1+o(1))\sum_{s=1}^t\binom ts U^{-s}2^{\binom s2}=o(1).
$$
The suffix together with the $2d$ earlier vertices gives a blue $K_k$ in the quotient, chosen using only the blue bins and their projected labels. [Certified zero-diagonal second moment](NOISY_ORDERED_POLARITY.md#a-residual-clique-calculation)

For a chosen blue edge $x<y$ with equal first vectors, its two endpoints alone form a two-vertex gadget with span rank one. If their first vectors are distinct, use the gap before the first blue bin and the gap immediately after the bin of $x$. These provide two fresh independent lists of $L$ projected labels before $x$ and between $x$ and $y$, respectively. Conditional on the blue-bin labels, the four-anchor calculation gives a gadget with only $xy$ blue and span rank three, with probability $1-\exp[-\Omega(k)]$. In brief, put $d_0=a_x+a_y$ and choose one first vector $a_v$ in $\ker b_x\cap\ker b_y\setminus\{0,d_0\}$ from the earlier gap. The middle gap must supply $a_w=a_v+d_0$ and $b_w(a_v)=b_w(a_x)=0$. A prescribed pair succeeds with probability $\Theta(2^{-P})$. The pair count has mean $\Theta(L^2 2^{-P})$ and variance at most that mean plus $O(L^3 2^{-2P})$. The mean grows exponentially because $P\le k$. This also proves the error estimate uniformly in the endpoint labels. A union bound over the edges of the chosen blue clique makes every edge usable with probability $1-o(1)$, with no independence requirement between different edges' gadgets. [Four-anchor calculation](POLARITY_PIVOTAL_EDGES.md#isolating-one-blue-edge)

## Simultaneous witnesses and adversarial iteration

For each fixed $W$ of rank at most $3D$, a package in each of the first $D$ intervals supplies a blue clique and all its gadgets with probability $1-o(1)$ uniformly. In the last interval a package instead supplies an original red clique of order $P=p-\dim W$ in its quotient with probability $1-o(1)$. Indeed the retained labels supply at least $L$ vertices, and $L/(P^2 2^{(P-1)/2})$ grows exponentially, so the full-rank red second moment applies. [Full-rank red clique](POLARITY_PIVOTAL_EDGES.md#a-full-rank-red-clique)

For a fixed subspace, packages in an interval are independent. A Chernoff bound gives at least $B/2$ good packages except with probability $\exp[-\Omega(B)]$. There are at most $(3D+1)2^{3Dp}$ subspaces of the allowed ranks, by encoding a generating list. Since
$$
B\ge2^{\kappa\varepsilon k/2-O(\log k)},
$$
a union bound over subspaces and intervals still gives probability tending to one. This is a single event on the original labeled sample. It permits choosing a quotient adaptively from earlier selections. A deletion of at most $B/8$ vertices leaves an untouched good package for every such subspace and interval, because packages are disjoint within an interval.

Now expose the adversary's deletions and recoloring. Start with an empty red prefix and $W=\{0\}$. At each of the first $D$ intervals, use an untouched good package for the current span $W$. If its blue clique remains blue, it settles the claim. Otherwise some edge of it was recolored. Select that edge's two- or four-vertex gadget. The gadget is red after recoloring, and every edge to the earlier prefix was originally red because the package filter required $b|_W=0$. Its first vectors increase the rank of $W$ by one or three, respectively, since the certified gadget ranks were computed in the quotient by $W$. Therefore each round adds one more prefix vertex than its rank gain.

If all $D$ steps continue, the resulting prefix has size $r+D$ and rank $r\le3D$. In the last interval use an untouched package with a red clique of order $p-r$ in the quotient. Its vertices see the entire prefix in red by the same filter. The total red clique has order $(r+D)+(p-r)=k$. Further blue-to-red changes preserve it.

## Smaller dimensions via a fixed flag

A second argument covers every integer $10\le p\le(1/2+\varepsilon/2)k$ uniformly. It also gives a finite sufficient condition closer to $\log_2 N$. Use a full flag $0=W_0<W_1<\cdots<W_p$ with $\dim W_i=i$ and split the positions into $p$ equal consecutive intervals of size $\lfloor N/p\rfloor$. In interval $i$ retain $a\in W_i\setminus W_{i-1}$ and $b|_{W_{i-1}}=0$. The probability is $1/(2^p-1)$, as in the [flag calculation](NOISY_ORDERED_POLARITY.md#small-and-intermediate-dimensions). All edges between different retained cells are red and stay red under every allowed recoloring.

Let $s=\lceil k/p\rceil$, $T=\binom{k+s-2}{s-1}$, and $\mu=\lfloor N/p\rfloor/(2^p-1)$. The elementary Erdős–Szekeres recurrence gives $R(k,s)\le T$. If $\mu\ge4T$, then except with probability at most $p\exp(-\mu/8)$ every cell has at least $\mu/2$ vertices. After any $\lfloor\mu/4\rfloor$ deletions each still has at least $T$. Under any recoloring, either one cell contains a blue $K_k$, or each contains a red $K_s$. In the latter case their red join has at least $ps\ge k$ vertices.

For $10\le p\le\sqrt k$, put $a=s-1<k/p$. The binomial theorem gives $T\le\binom{k+a}{a}\le(11/10)^k11^a<2^{k/2}$, where $11^{11}<32\cdot 10^{10}$. Here $\log_2\mu\ge(1/2+\varepsilon)k-O(\sqrt k+\log k)$. For $\sqrt k<p\le(1/2+\varepsilon/2)k$, the bound $a<\sqrt k$ gives $T\le(2k)^{\sqrt k}=2^{o(k)}$, while $\log_2\mu\ge\varepsilon k/2-O(\log k)$. This establishes the uniform range and allows exponentially many adversarial deletions there as well. At $p=1$ every original edge is blue, so choosing arbitrary blue-to-red changes can realize every coloring of the complete graph.

The same conclusion holds for fixed $p=9$ using the Lu–Wang off-diagonal bound in place of the binomial estimate. For large $k$, $\lceil k/9\rceil\le\lfloor .12k\rfloor$, and their bound gives $R(k,\lfloor .12k\rfloor)\le\exp[(.344+o(1))k]$ with $.344<(\log 2)/2$. The cells therefore exceed the required Ramsey number exponentially. [Lu–Wang, Section 2](https://arxiv.org/html/2609.14525v1#S2) · [Exact source-profile check at .12](verify_weighted_spines.py)
