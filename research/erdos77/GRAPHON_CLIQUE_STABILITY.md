# A sharp bound for monochromatic cliques in a fixed graphon

Let $W:[0,1]^2\to[0,1]$ be a symmetric measurable function. Put $e_t=\binom t2$ and let $p_t(W)=t(K_t,W)+t(K_t,1-W)$ for $t\ge2$. Here $t(K_t,U)$ is the integral of $\prod_{i<j}U(x_i,x_j)$ over $t$ independent uniform points. Define

$$
r=\liminf_{t\to\infty}p_t(W)^{1/e_t},
\qquad
P=\operatorname*{ess\,sup}_{x,y}\max\{W(x,y),1-W(x,y)\}.
$$

**Theorem.** For every $W$,

$$
r^2\ge P(1-r),\qquad
r\ge f(P):=\frac{\sqrt{P^2+4P}-P}{2}.
\tag{1}
$$

For every $P\in[1/2,1]$ there is a two-block graphon attaining equality, for which the limit exists. In particular $r=1/2$ holds exactly when $W=1/2$ almost everywhere. More quantitatively, if $r\le1/2+\epsilon<1$, then

$$
\|W-1/2\|_\infty=P-1/2
\le \frac{3\epsilon+2\epsilon^2}{1-2\epsilon}.
$$

## Finding pieces with controlled probabilities

Write $|A|$ for Lebesgue measure. We will use the following elementary observation. If a $\{0,1\}$-valued graphon $D$ has $t(K_s,D)=0$ for some $s\ge2$, then every positive-measure set contains a positive-measure subset on whose square $D=0$ almost everywhere. Restrict to the given set and argue by induction. For $s=2$ the whole restriction works. For $s>2$, if $D$ has positive edge density, Fubini gives a point whose neighborhood has positive measure and zero $K_{s-1}$ density in $D$. Induction on that neighborhood finishes. Whenever every positive-measure set has a subset with a hereditary property of this kind, we can partition the space up to a null set into countably many such pieces. At each step take a piece of at least half the supremal available measure. A positive-measure final remainder would contain a fixed positive-measure piece available at every step. This countable partition property for graphons omitting a finite graph also appears in [Doležal, Hladký and Máthé, *Cliques in dense inhomogeneous random graphs*](https://arxiv.org/abs/1510.02335).

First, if $r<1$, every positive-measure $E$ contains a piece $A$ of positive measure with $\eta\le W\le1-\eta$ almost everywhere on $A^2$ for some $\eta>0$. To prove this, suppose such a piece is absent from $E$. For each $0<\eta<1/2$, the graphon

$$
D_\eta=\mathbf 1_{\{W<\eta\ \text{or}\ W>1-\eta\}}
$$

has positive clique density at every finite size on $E$. Otherwise the preceding observation produces the required piece. For any $m$ choose a clique of $D_\eta$ on $R(m,m)$ points, all distinct density points of $E$, with every off-diagonal pair a Lebesgue point of $W$. Such tuples have positive measure. Finite Ramsey theory supplies $m$ points on which one fixed color $U\in\{W,1-W\}$ has all pair values below $\eta$. Around each point take a small interval intersected with $E$. As their common radius tends to zero the measures of these disjoint pieces are asymptotically equal. Differentiation on their off-diagonal rectangles shows that on the square of their union the mean of $U$ is at most $\eta+1/m+o(1)$. The $1/m$ allows arbitrary values on the diagonal rectangles.

Thus for every $d>0$ there is a fixed positive-measure $A\subseteq E$ on whose square one color has mean density at most $d/2$. For a fixed $\gamma>0$ choose $d>0$ so small that every sufficiently large $n$-vertex graph of edge density at most $d$ contains a clique or independent set of size at least $(2/\gamma)\log n$. This is the density theorem of [Erdős and Szemerédi, *On a Ramsey type theorem*, Theorem 2](https://doi.org/10.1007/BF02018669). Sample $n=\lceil e^{\gamma t}\rceil$ vertices uniformly in $A$ and draw their edges independently conditional on the points. By Markov's inequality their sparse color has density at most $d$ with probability at least $1/2$. For large $t$ the expected number of monochromatic $t$-sets is therefore at least $1/2$. Returning to the unrestricted graphon gives

$$
p_t(W)\ge\frac{|A|^t}{2\binom nt}.
$$

Taking $e_t$-th roots gives $r\ge e^{-2\gamma}$. Since $\gamma>0$ was arbitrary this forces $r=1$. Consequently for $r<1$ we can partition into countably many pieces with both probabilities bounded away from zero on each diagonal square. The bounds may vary between pieces.

Next fix $r<\rho<1$ and one such piece $A$, with lower bound $\eta$. For either color $U$, the indicator of $U>\rho$ on $A^2$ has zero clique density at some finite size. Otherwise, for arbitrarily large $m$, choose $m$ distinct density points of $A$ with every pair a Lebesgue point of $\log U$ restricted to $A^2$ and with all pair values of $U$ above $\rho$. Here one can extend the bounded function $\log U$ on $A^2$ by zero outside. Localization on equal intervals intersected with $A$, as above, produces a positive-measure $B$ with

$$
\frac{1}{|B|^2}\int_{B^2}\log U
\ge (1-1/m)\log\rho+(1/m)\log\eta-o(1).
$$

For fixed $B$, restricting all $t$ points to $B$ and applying Jensen gives $t(K_t,U)\ge |B|^t\exp(e_t|B|^{-2}\int_{B^2}\log U)$. Taking the lower limit in $t$, then arbitrarily accurate localization and $m\to\infty$, would yield $r\ge\rho$.

Finite two-color Ramsey theory now shows that the union of the two indicators of $U>\rho$ has zero clique density at a finite size. Indeed, a random tuple almost surely avoids the forbidden clique in each individual indicator, and a sufficiently large clique in their union contains one of the forbidden cliques. Partition each $A$ using the initial observation. On every resulting piece $A_i$,

$$
1-\rho\le W\le\rho\quad\text{almost everywhere on } A_i^2 .
\tag{2}
$$

In particular $r\ge1/2$, since a choice $r<\rho<1/2$ would make (2) impossible.

## Bounding the strongest bias

For $r=1$ inequality (1) is immediate. Otherwise take $r<\rho<1$ and use (2). On any positive-measure rectangle $A\times B$ with $A\subseteq A_i$, $B\subseteq A_j$, write $p$ for the mean of one color $U$. Allow $i=j$. For $u=\lfloor t/2\rfloor$, $v=t-u$, require the first $u$ points to lie in $A$ and the remaining $v$ in $B$. Conditional on this, the product over the internal edges is at least $(1-\rho)^{e_u+e_v}$, where $e_1=0$. The mean of the product over the $uv$ cross edges is at least $p^{uv}$. To see this, integrate the $v$ points on the second side first, apply Jensen to the $v$-th power over the first side, then apply Jensen to the $u$-th power of the degree on the second side. It follows that

$$
p_t(W)\ge |A|^u |B|^v(1-\rho)^{e_u+e_v}p^{uv}.
$$

Both edge exponents divided by $e_t$ tend to $1/2$. Hence $r^2\ge (1-\rho)p$. The supremum of these rectangle means over both colors and all pairs of pieces is $P$. Indeed, in any positive-measure set of pairs with color value above $P-\epsilon$ choose a Lebesgue point in one of the countably many product pieces, with each coordinate a density point of its piece. The means on small intervals intersected with the respective pieces tend to the value at that pair. Let $\rho\downarrow r$ to obtain (1).

## Equality for every bias

Put $r_0=f(P)$ and split the interval into two halves. Give red probability $1-r_0$ inside either half and $P$ between them. The relation $r_0^2=P(1-r_0)$ gives $1-r_0\le r_0\le P$, so the largest probability over both colors is $P$. A blue clique has probability at most $r_0^{e_t}$, and restricting all points to one half gives at least $2^{-t}r_0^{e_t}$. For a red clique with $j$ points in the first half, the conditional probability is

$$
(1-r_0)^{e_t-j(t-j)}P^{j(t-j)}.
$$

This is largest at $j=\lfloor t/2\rfloor$. Its $e_t$-th root tends to $\sqrt{P(1-r_0)}=r_0$, and this allocation occurs with probability at least $2^{-t}$. Thus the total density has limiting root $r_0$. At $P=1/2$ this is the fair constant graphon. At $P=1$ every cross edge is red and the limit is $(\sqrt5-1)/2$. Swapping colors gives the example with all cross probabilities zero. For a graphon taking only the values zero and one, the first part of the proof gives the stronger conclusion $r=1$, since it has no diagonal piece bounded away from the endpoints.

## What transfers to finite Ramsey colorings

Suppose $G_i$ has order $n_i\to\infty$ and converges in cut distance to $W$. Let $p_t^{\rm inj}(G_i)$ be the fraction of $t$-subsets which are monochromatic. For every fixed $t$, $p_t^{\rm inj}(G_i)\to p_t(W)$ by fixed-subgraph counting and the vanishing collision probability. [Borgs, Chayes, Lovász, Sós and Vesztergombi, *Convergent sequences of dense graphs I*](https://arxiv.org/abs/math/0702004)

Fix $0<q<f(P)$. There are an integer $T$ and integers $s_i\to\infty$ such that

$$
p_t^{\rm inj}(G_i)\ge q^{e_t}\qquad(T\le t\le s_i)
$$

for all sufficiently large $i$. Indeed, choose $q<q'<f(P)$. The graphon satisfies $p_t(W)\ge(q')^{e_t}$ for every sufficiently large $t$. Each fixed finite interval of sizes transfers with the slack between $q'$ and $q$. A diagonal choice gives $s_i$, which can be decreased to grow arbitrarily slowly.

The window also admits a bound in terms of the cut distance. Set $d_i=\delta_\square(G_i,W)+1/n_i$. The graphon counting lemma for the two colors and the union bound on sampling collisions give $|p_t^{\rm inj}(G_i)-p_t(W)|=O(t^2d_i)$, with an absolute constant. For fixed $0<q<q'<f(P)$ one may take $s_i=\lfloor c\sqrt{\log(1/d_i)}\rfloor$ for any $0<c<\sqrt{2/\log(1/q')}$. Indeed, $t^2d_i/(q')^{e_t}=o(1)$ uniformly up to that size, and the difference between $(q')^{e_t}$ and $q^{e_t}$ absorbs the error for $t\ge T$.

In particular, if $P>1/2$, take $1/2<q<f(P)$ and $A>q^{-1/2}$. Whenever $t=t_i\to\infty$ within this range and $m=\lceil A^t\rceil\le n_i$, the expected number of monochromatic $t$-sets in a uniform $m$-subset is at least $\binom mt q^{e_t}=\exp(\Omega(t^2))$. Here $A$ can be strictly below $\sqrt2$. This applies to any cut-convergent sequence of true Ramsey witnesses. It gives a limitation on sampling followed by a first-moment count of all cliques. Exceptional induced subsets can still avoid every such clique, and the argument gives no prescribed growth rate for $s_i$ relative to the forbidden size of the witness.
