# Large monochromatic rectangles inside Ramsey colorings at Spencer's order

Put $\varphi=(1+\sqrt5)/2$ and $\gamma=\log_2\varphi=0.69424\ldots$. For all sufficiently large $k$ there is a red–blue coloring of
$$
 n=\left\lfloor \frac{\sqrt2}{e}\,k2^{k/2}
       \exp\!\left(-\frac{(3/2)\ln k+2}{k}\right)\right\rfloor
$$
vertices avoiding every monochromatic $K_k$ with the following property. For every fixed $\delta>0$, every induced subset of at least $\delta n$ vertices contains disjoint sets $X,Y$ with all edges between them red and
$$
 \min(|X|,|Y|)\ \ge\ n^{\gamma}\exp[-O(\sqrt{k\ln k})].
 \tag{1}
$$
The implicit constant can be taken independent of fixed $\delta$ for all sufficiently large $k$ depending on $\delta$. The order of the witness has the classical Spencer leading constant. This gives a limitation on strengthening the hard-cut theorem from partitions to pairs of sets with unused vertices. The $k$th root of the order in this construction tends to $\sqrt2$. [Spencer, *Ramsey's theorem—A new lower bound*](https://doi.org/10.1016/0097-3165(75)90071-0) · [Induced sets with hard partition cuts](HARD_CUT_CORE.md)

## A template whose edges force red rectangles

First fix any $0<\beta<\gamma$. Partition the vertices into $B=\lceil n^{1-\beta}\rceil$ blocks with sizes differing by at most one. We need a triangle-free graph $H$ on the block labels, with maximum degree $O(\ln B)$ and independence number $o(B)$. Here is one construction. On $2B$ labels include edges independently with probability $\ln(2B)/(2B)$. The expected number of triangles is $O((\ln B)^3)$, so with probability tending to one it is less than $B/2$. The binomial upper-tail bound and a union bound make the maximum degree at most $10\ln(2B)$ with probability tending to one. For $j=\lceil 2B/\sqrt{\ln(2B)}\rceil$ the expected number of independent $j$-sets is at most $\binom{2B}j\exp[-j(j-1)\ln(2B)/(4B)]=o(1)$. Choose a graph with all three properties, remove one vertex from each surviving triangle and retain any $B$ vertices.

Force every edge between blocks corresponding to an edge of $H$ to be red. This ensures (1) at side order $\Omega_\delta(n^\beta)$ in any completion. Indeed, for any $U$ with $|U|\ge\delta n$, the blocks meeting $U$ in fewer than $\delta n/(2B)$ vertices contribute at most $\delta n/2$. Since every block has size at most $\lceil n/B\rceil$, a positive fraction of all labels meet $U$ in at least $\delta n/(2B)$ vertices. Two such labels must be adjacent in $H$ for large $k$, since its independence number is $o(B)$. Their intersections with $U$ give the two sets.

## Choosing probabilities near a forced edge

Set $p=\varphi^{-2}$, so $1-p=\varphi^{-1}$, and take a positive integer $L$. On every unforced pair at template distance at most $L$, including pairs within a block, color red independently with probability $p$. On all other pairs use independent fair colors. Disconnected labels have infinite distance. Let $J$ join distinct host vertices whose labels are at distance at most $L$. Then
$$
 \Delta(J)\le \lceil n/B\rceil (1+\Delta(H))^L .
 \tag{2}
$$
The coloring choices remain independent on all unforced edges. The distance bias reduces the chance that two red cliques on opposite sides of a prescribed pair join to form a red $K_k$.

The following local version of Mantel's bound controls concentration on several nearby labels. Give the labels of any triangle-free graph an arbitrary probability distribution $(a_i)$. Write $h=\sum_{ij\in E(H)}a_i a_j$, counting each unordered edge once. For independent labels $X,Y$, let $u=\Pr[\operatorname{dist}_H(X,Y)\le L]$. Then
$$
 4h\le u+1/L,\qquad 4h\le1.                                     \tag{3}
$$
Sample $L+1$ independent labels and put a graph on the sample positions by joining adjacent labels. The resulting graph remains triangle-free even for repeated labels. Its expected edge count is $L(L+1)h$. In each connected component of size $v$ there are at most $v^2/4$ edges. Every pair of positions in that component has template labels at distance at most $L$. The expected sum of squared component sizes is therefore at most $(L+1)+L(L+1)u$, counting diagonal and ordered off-diagonal pairs. This proves the first inequality. For the second use samples of arbitrarily large size and bound $u$ by one.

Consider a candidate $k$-set. Between different components of its induced graph in $J$, all probabilities are fair. Within a component of size $s$, use the empirical label distribution $a_i$. Let $\lambda=-\log_2(2p)=2\gamma-1\in(0,1)$. Relative to all its pairs being independently fair, the logarithm to base two of the multiplicative change in its all-red probability equals
$$
 s^2\big[(1+\lambda)h-\lambda u/2\big]+\lambda s/2.
$$
Indeed there are $s^2h$ forced-red pairs and $(s^2u-s)/2-s^2h$ unforced biased pairs. By (3) the red expression is at most $s^2[(1-\lambda)/4+\lambda/(2L)]+\lambda s/2$. The all-blue probability is zero in the presence of a forced edge. Otherwise its logarithmic change is at most $(s^2/2)\log_2(2(1-p))$. Thus one quadratic bound for both colors is
$$
 A_L s^2+\lambda s/2,\qquad
 A_L=(1-\gamma)/2+\lambda/(2L).                                   \tag{4}
$$
There is no change at an isolated vertex.

## Checking every unforced edge in the local lemma

Fix an unforced edge $f$, and let $S$ be a uniform $k$-set containing its two endpoints. Let $l$ be $k$ minus the number of components of $J[S]$. For $l\ge2$, its probability is at most
$$
 \left(k^2\Delta(J)/(n-k)\right)^{l-1}.                            \tag{5}
$$
A spanning forest has $l$ edges. Delete an edge separating the two fixed positions if they are connected, or any edge otherwise. There are at most $k^{2(l-1)}$ candidate remaining forests. Root any component with an anchor at that anchor and expose parents before children. For each fixed forest a fresh child's chance to be a required neighbor of its parent is at most $\Delta(J)/(n-k)$. [Rooted forest argument and finite local-lemma criterion](ROBUST_SPENCER.md)

When $l\ge1$, the nontrivial component sizes satisfy $\sum s\le2l$ and $\sum s^2\le(l+1)^2$. For the latter, combine positive component ranks $i,j$ using $(i+1)^2+(j+1)^2\le(i+j+1)^2$. Consequently (4) bounds either probability ratio by $2^{A_L(l+1)^2+\lambda l}$. For $l=0$ or $1$ there is at most one non-fair edge in $S$. The sum of the two monochromatic probabilities is then **exactly** $2\cdot 2^{-\binom k2}$, regardless of that one edge's red probability, including forced red. These probabilities average over all random edge colors, including that of $f$.

Since $(l+1)^2/(l-1)\le k+6$ for $2\le l\le k-1$, the excess expected ratio above the fair two-color total is at most
$$
 2\sum_{j=1}^{k-2} Q^j,\qquad
 Q=\frac{k^2\Delta(J)}{n-k}\,2^{A_L(k+6)+2\lambda}.
$$
For fixed $\beta<\gamma$, take $L>\lambda/(\gamma-\beta)$. Equations (2) and $\log_2 n=k/2+O(\ln k)$ give $Q=n^{\beta-1+2A_L+o(1)}=o(1)$. The resulting bound is uniform in the anchor edge.

Let $W(f)$ sum the probabilities of all possible monochromatic $k$-set events depending on the random color of $f$, with red and blue events indexed separately. We have shown
$$
 W(f)\le(2+o(1))\binom{n-2}{k-2}2^{-\binom k2}.
$$
At the displayed $n$, Stirling's formula gives $k^2\binom{n-2}{k-2}2^{-\binom k2}\to1/(2\sqrt{2\pi})<1/4$. Thus $\binom k2\max_f W(f)<1/4$ eventually. Every possible monochromatic event uses at least one unforced edge since the forced graph is triangle-free. Its probability is at most $\max_f W(f)=o(1)$. The asymmetric local lemma with event weights twice their probabilities gives a positive probability of a completion with no monochromatic $K_k$. [Finite criterion and Stirling calculation](ROBUST_SPENCER.md)

## Approaching the exponent in a single sequence

For large $k$ set $t=\sqrt{\ln k/k}$, $L=\lceil1/t\rceil$ and $\beta=\gamma-8t$. In (2) the factor $(1+\Delta(H))^L$ is at most $\exp[(1+o(1))\sqrt{k\ln k}]$, since $\Delta(H)=O(k)$. Dividing its log by $\ln n\sim(k/2)\ln2$ gives at most $4t$ for large $k$. Thus $\ln\Delta(J)/\ln n\le\gamma-4t+O(1/\ln n)$. Also $2A_L\le1-\gamma+\lambda t$. Substituting in $Q$ gives $\ln Q\le-(4-\lambda)t\ln n+O(\ln k)\to-\infty$. All rooted probability estimates and the local lemma still hold. Since the rectangle sides have order $\Omega_\delta(n^\beta)$, this proves (1).

The value $\gamma$ has a specific role in this proof. For a general within-block red probability $p$, two equally weighted adjacent blocks give the red quadratic coefficient $(1+\log_2(2p))/4$. One isolated block gives the blue coefficient $\log_2(2(1-p))/2$. Paying for both in the forest estimate requires $\beta<\min\{-\tfrac12\log_2 p,-\log_2(1-p)\}$. Its maximum occurs at $p=(1-p)^2$. This explains the parameter choice. The largest rectangle exponent attainable by other Ramsey constructions remains undetermined here.

The Lean module verifies the passage from the per-component edge bounds and distance containment to the finite ordered-pair count and the rational normalization in (3). The independent finite replay checks the inequality on all labeled five-vertex triangle-free templates through isomorphism, as well as anchored forests and small biased colorings. The asymptotic construction and the local lemma application are proved in this note. [Lean module](LocalMantel.lean) · [Exact finite replay](verify_spencer_planting.py)
