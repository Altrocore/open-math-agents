# The cost of certifying a repair by a partition

On $n=\lfloor 2^{k/2}\rfloor$ vertices, a fair red graph already avoids $K_k$ with probability tending to one. Suppose we try to certify this by splitting the vertices into classes and bounding the red clique number separately in each class. Even if we choose the partition after seeing every edge, allow arbitrary edits inside each class, and choose which pairs of classes can be joined, a certificate with subexponentially many classes and all clique bounds at most $k/2$ typically costs at least $(1/2-o(1))\binom n2/(2k)$ deletions. A certificate costing $o(n^2/k)$ must put almost all vertices in one class whose clique bound is $(1-o(1))k$. The statements below also bound the probability of exceptions.

## Certificates and cost

Write $M=\binom n2$. A certificate consists of a partition with nonempty classes $V_i$, positive integer bounds $b_i\le k-1$, and a simple graph $H$ on the classes. Require $\sum_{i\in Q} b_i\le k-1$ for each clique $Q$ of $H$, including singletons. The allowed red graph has no edges between classes $ij\notin E(H)$ and contains no $K_{b_i+1}$ inside $V_i$. Every clique uses classes forming a clique of $H$, so these constraints suffice for red $K_k$-avoidance.

For given data $P$, let $T_P(G)$ be the fewest edges that must be deleted from $G$ to satisfy the constraints. It is exactly the sum of all red edges across forbidden pairs of classes and the optimal deletion counts within individual classes. These internal repairs may depend on the entire input. Let $z_P$ be the fraction of vertices whose class has $b_i\le\rho k$, with $0<\rho\le1$ fixed.

Suppose $\liminf (\ln n)/k\ge A>0$, and the number of classes is at most $t=t(k)$, where $\limsup (\ln t)/(\ln n)\le\gamma<1$. Define

$$
 f(v)=\frac{2}{v^2}\left(dv-\frac{d(d+1)}2\right),\qquad d=\lfloor v\rfloor,\quad v>0 .
$$

This is zero on $(0,1]$, is increasing from zero to one on $[1,\infty)$, and satisfies $f(2)=1/2$. For fixed $z\in(0,1]$, set $v=2(1-\gamma)A/(\rho\ln2)$. Whenever $0\le u< z^2 f(v)$, there exists $c>0$ such that, for all sufficiently large $k$,

$$
 \Pr_{G(n,1/2)}\left[\exists P:\ z_P\ge z,\quad T_P(G)\le u\,M/(2k)\right]
 \le \exp(-c M/k).                                                   \tag{1}
$$

For instance, at the classical order $n=\lfloor 2^{k/2}\rfloor$ and with $t=\exp(o(k))$, the exponent in (1) applies to every fixed $u<1/2$ if all bounds are at most $k/2$. If the largest bound is $o(k)$, it applies for every fixed $u<1$. The latter constant is attained to leading order by deleting the red edges within a fixed balanced partition into $k-1$ independent classes. There are $(1+o(1))M/k$ internal edge positions, each red with probability $1/2$.

## Proof

Fix $P$ with $z_P\ge z$. Retain the classes with $b_i\le\rho k$ and $m_i=|V_i|\ge n/(tk)$. Their total order $m$ is at least $(z-1/k)n$. For a tilted density $0<p<1/2$, fix $S>\rho$ with $S\ln(1/p)/2<(1-\gamma)A$, and put $\ell=\lfloor Sk\rfloor$. Inside each retained class the mean minimum deletion count in $X\sim G(n,p)$ is at least

$$
 (1-o(1))p\binom{m_i}2
 \frac{\binom{\ell}2-\mathrm{ex}(\ell,K_{b_i+1})}{\binom{\ell}2}.
$$

This is the edge-rooted clique incidence estimate. Its error is uniform here. In its proof the variance bound uses the ratio $2\ell^2 p^{-(\ell+1)/2}/m_i$, which is exponentially small in $k$ by the strict choice of $S$. The truncation depends only on $\ell,m_i,p$ and works simultaneously as an expectation bound for every $b_i$. By Turán's theorem the displayed ratio is exactly $\ell f(\ell/b_i)/((\ell-1)b_i)$. [Rooted estimate and proof](AVOIDANCE_ENTROPY.md#the-cost-of-destroying-every-k-clique)

The total sizes and clique bounds of the retained classes satisfy

$$
 \sum_i\frac{m_i^2}{b_i}+
 2\sum_{\substack{i<j\\ij\notin E(H)}}m_i m_j
 \ \ge\ \frac{m^2}{k-1}.                                             \tag{2}
$$

Replace class $i$ by a clique on $b_i$ positions, each of weight $m_i/b_i$. Connect two positions in different classes precisely when their classes are compatible. This graph has clique number at most $k-1$. Its total squared weight plus the weight of ordered pairs of distinct nonadjacent positions is the left side of (2). To see the bound, whenever two nonadjacent positions have positive weight, move all of their combined weight to whichever has the larger weighted neighbor sum. This cannot decrease the sum of edge products. It eliminates one positive position. Once the support is a clique, Cauchy–Schwarz makes the sum of squared weights at least $m^2/(k-1)$. Since total weight squared minus twice the sum of edge products never increased, (2) follows. [Motzkin and Straus](https://doi.org/10.4153/CJM-1965-053-6)

Every forbidden join contributes $p\,m_i m_j$ in expectation. Summing the internal bounds, using monotonicity of $f$, and applying (2) therefore gives

$$
 \mathbb E T_P(X)\ \ge\ (p z^2 f(S/\rho)-o(1))\,M/k.
$$

Replacing $m_i(m_i-1)$ by $m_i^2$ in the sums costs at most $O(n)=o(M/k)$. Class pairs discarded before (2) can only increase the actual cost.

Let $Y$ be a fair graph conditioned on $T_P(Y)\le uM/(2k)$, assuming the event has positive probability $q_P$. The entropy coupling gives a joint law of $X,Y$ with $\mathbb E|E(X)\setminus E(Y)|\le(-\ln q_P)/\ln((1-p)/p)$. Deleting these extra edges followed by the successful repair in $Y$ proves $T_P(X)\le |E(X)\setminus E(Y)|+uM/(2k)$. For $u<z^2 f(v)$ we can take $p<1/2$ sufficiently close to $1/2$ and then $S$ close enough to $2(1-\gamma)A/\ln(1/p)$ from below to have $2pz^2 f(S/\rho)>u$. The gap is uniform over $P$, giving $q_P\le\exp(-c' M/k)$. [Entropy coupling](AVOIDANCE_ENTROPY.md#coupling-two-densities)

With $t$ labeled positions, including unused labels, the number of certificates is at most $t^n k^t 2^{\binom t2}$. Its logarithm is $o(M/k)$ since $\ln n\ge (A-o(1))k$ and $t\le n^{\gamma+o(1)}$. The union bound proves (1).

## A single class must carry the original problem

Suppose $t=\exp(o(k))$ and $\liminf (\ln n)/k\ge(\ln2)/2$. For each fixed $0<\epsilon<1/2$ and each sequence $u_k\to0$, the probability of a certificate costing at most $u_k M/(2k)$ **and lacking** a class of order at least $(1-\epsilon)n$ with bound at least $(1-\epsilon)k$ is at most $\exp(-c_\epsilon M/k)$ for all sufficiently large $k$.

Apply (1) with $\rho=1-\epsilon$ and $z=\epsilon/2$. Outside its exceptional event, the classes of bound greater than $(1-\epsilon)k$ carry total mass $h n$ with $h>1-\epsilon/2$. Any two of these classes are incompatible because their bounds sum to more than $k-1$. If their largest size is at most $(1-\epsilon)n$, the number of forced-blue positions between them is at least $h(h-1+\epsilon)n^2/2$, a fixed positive fraction of $n^2$. For any one certificate a fair graph has fewer than a quarter of these positions red with probability $\exp[-\Omega_\epsilon(n^2)]$ by the binomial tail. The count of certificates above preserves this estimate. This proves the claim.

At $n=\lfloor2^{k/2}\rfloor$ the unrestricted deletion count is zero with probability tending to one, since $\binom nk 2^{-\binom k2}\le 2^{k/2}/k!\to0$. Thus the large class requirement already occurs at a scale where a cheap repair is available. At orders within a subexponential factor of the actual Ramsey threshold, proving the existence of sufficiently inexpensive repairs still requires information about those orders. [Root criterion](AVOIDANCE_ENTROPY.md#a-one-color-edit-test-for-the-diagonal-root)
