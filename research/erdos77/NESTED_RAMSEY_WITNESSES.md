# An infinite coloring with matching induced Ramsey orders at many scales

Write $S_t=(\sqrt{2}/e)t2^{t/2}$, $m_t=\lceil S_t\rceil$, and
$N_t=\lfloor S_t\exp(-5\ln(t)/t)\rfloor$. For positive integers $n$, let $[n]=\{1,\ldots,n\}$. There exist an absolute constant $c>0$, an integer $t_0$, and one red-blue coloring of the pairs of positive integers with the following properties.

1. For every $t\ge t_0$, the prefix $[N_t]$ has no monochromatic $K_t$.
2. For every $t\ge t_0$ and every integer $m\ge m_t$, put $J=\lfloor cm/t^4\rfloor$. Every $m$-element subset of $[N_J]$ contains, **in each color**, at least
   $$
   \tfrac12\binom mt 2^{-\binom t2}
   $$
   cliques of order $t$. We take $t_0$ large enough that $J\ge t$ throughout.

Consequently, in the host $[N_k]$, if $t_0\le t\le k\le\lfloor cm_t/t^4\rfloor$, the largest order of an induced subset avoiding a monochromatic $K_t$ lies in $[N_t,m_t)$. The same bounds hold separately for avoiding a red $K_t$ and for avoiding a blue $K_t$. The lower witness is always the same prefix $[N_t]$. The upper bound follows by testing subsets of exactly $m_t$ vertices. More generally the second property gives the stated clique counts at *every* order $m$ for which $k\le\lfloor cm/t^4\rfloor$.

These three maximum orders are therefore $(1+O(\ln t/t))S_t$ uniformly, for example throughout
$$
2\log_2 k+6\log_2\log_2 k+C\le t\le k
$$
with a sufficiently large absolute $C$. Indeed $m_t/t^4\asymp 2^{t/2}/t^3$, which increases for large $t$. The leading coefficient $2$ at the lower endpoint is necessary when both one-color upper bounds are required. Every coloring of $[N_k]$ contains a monochromatic clique on $\lfloor k/4\rfloor$ vertices by the elementary bound $R(j,j)\le4^{j-1}$. This set avoids the opposite color for every $t\ge2$, whereas $S_t=o(k)$ for $t\le(2-\epsilon)\log_2 k$ and fixed $\epsilon>0$.

In particular, at $t=k-1$ these $K_k$-avoiding hosts have order $(1+o(1))S_k$. Their largest sets avoiding the top cliques have size $(1/\sqrt2+o(1))N_k$, even when only one specified color needs to be avoided. Opposite-color cliques always intersect in at most one vertex. Any improvement by a fixed factor over this retention ratio at the classical lower-bound scale must therefore use another property of the host. The orders $N_k$ are constructed lower bounds for $R(k,k)-1$. The comparison of the constructed orders with the true maxima is precisely the issue for applying this obstruction to Erdős #77. [Spencer's ordinary Ramsey lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

## Conditioning on the nested prefixes

Fix a finite top level $K\ge t_0$. Start with independent fair edge colors on $[N_K]$. At each level $t_0\le i\le K$ forbid the event that a given $i$-subset of $[N_i]$ is monochromatic. Retain a constraint for $Q$ of size $i$ only if $|Q\cap[N_j]|<j$ for every $t_0\le j<i$. This preserves the avoidance event: any violated constraint at the smallest violated level survives the pruning. Increase $t_0$ so that the integer sequence $N_i$ is strictly increasing.

An event at level $i$ has probability $p_i=2^{1-\binom i2}$ and receives local-lemma weight $x_i=2p_i$. Write $u_i=\binom{N_i}i p_i$. Stirling's bound and the choice of $N_i$ give
$$
 u_i=O(2^i i^{-11/2}),\qquad N_i\asymp i2^{i/2}.
$$
The total weight at level $i$ through any given edge is at most
$$
 2u_i\,\frac{i(i-1)}{N_i(N_i-1)}=O(i^{-11/2}).                 \tag{1}
$$
Use the dependency graph in which two events share an edge variable. A retained event at level $h$ uses at most $\binom{\min(i,h)}2$ edges in $[N_i]$, by pruning when $i<h$. By (1) its neighbors have total weight at most $O(\sum_{i\ge t_0}i^{-7/2})$. Choose $t_0$ so that this is at most $1/2$. Then $\prod_{B\sim A}(1-x_B)\ge1-\sum_{B\sim A}x_B\ge1/2$. The asymmetric local lemma gives positive probability to avoiding all retained events. Denote this condition by $\mathcal C$.

We use the following consequence of the same elementary local-lemma induction. For an event $E$ determined by a specified set of edge variables, let $\Gamma(E)$ be the retained constraints depending on at least one of those variables. Then
$$
 \Pr(E\mid\mathcal C)\le\Pr(E)\prod_{B\in\Gamma(E)}(1-x_B)^{-1}.     \tag{2}
$$
Indeed the induction gives $\Pr(B\mid\text{any other subcollection is avoided})\le x_B$. Order the constraints outside $\Gamma(E)$ first. Their joint avoidance is independent of $E$, and each successive conditional avoidance probability in $\Gamma(E)$ is at least $1-x_B$.

For any $m$-set $U$, the constraints touching an edge of $U$ have total level-$i$ weight at most both $2u_i$ and $O(m^2i^{-11/2})$. For $t\ge t_0$ and $m\ge m_t$, splitting at $t/2$ bounds the total by
$$
 O(2^{t/2})+O(m^2 t^{-9/2})=o(m^2/t^4).                          \tag{3}
$$
The error is uniform in $K,U,m$. For the first term use $m_t\asymp t2^{t/2}$. Since $x_i\le1/2$, twice this total bounds the logarithm of the product in (2).

## Lower-tail probability on an arbitrary set of vertices

In an unconditioned set of size $m\ge m_t$, let $X$ be the red $K_t$ count and write $\mu(m)=\binom mt2^{-\binom t2}$. If $L$ is the intersection size of two independent uniform $t$-subsets of $[m]$, put $b_j(m)=\Pr_m(L=j)2^{\binom j2}$. We show that
$$
 \sum_{j=2}^t b_j(m)=O(t^4/m^2).                                  \tag{4}
$$
First take $m=m_t$. For $j\le t/2$, the union bound gives $b_j\le a_j=(t^2/m)^j2^{\binom j2}$. The ratio $a_j/a_2=((t^2/m)2^{(j+1)/2})^{j-2}$ is bounded by a geometric sequence with base tending to zero. Thus this range contributes $O(t^4/m^2)$. At the other end, for $0\le i\le t/2$,
$$
 b_{t-i}=\mu(m)^{-1}\binom ti\binom{m-t}i2^{-ti+i(i+1)/2}
 \le\mu(m)^{-1}\bigl(tm\,2^{-3t/4+1/2}\bigr)^i.
$$
The base tends to zero. Stirling's formula at $m=m_t$ gives $\mu(m_t)\asymp 2^t/\sqrt t$, so $1/\mu(m_t)=O(t^4/m_t^2)$.

To compare all $m\ge m_t$, write $(s)_j=s(s-1)\cdots(s-j+1)$. The union bound gives $\Pr_m(L=j)\le\binom tj(t)_j/(m)_j$. At $m=m_t$ the bound exceeds $\Pr_{m_t}(L=j)$ by at most a factor two: conditional on containing any specified $j$ points of the first set, the probability of hitting one of its remaining points is at most $t^2/(m_t-t)\le1/2$. Since $(m_t)_j/(m)_j\le(m_t/m)^j$, we obtain $b_j(m)\le2(m_t/m)^2 b_j(m_t)$ for $j\ge2$. This proves (4).

The ordered sum of joint clique probabilities over pairs sharing an edge, including the diagonal, is $\mu(m)^2\sum_{j=2}^t b_j(m)$. Janson's lower-tail inequality and (4) give an absolute $a>0$ with
$$
 \Pr(X<\mu(m)/2)\le \exp(-a m^2/t^4).
$$
The same bound holds for blue by symmetry. In the conditioned model (2) and (3) bound either failure probability on any fixed $U$ by $\exp(-a m^2/(2t^4))$ after increasing $t_0$. [Janson's lower-tail inequality](https://doi.org/10.1002/rsa.3240010209)

## All subset sizes and one infinite coloring

For fixed $t_0\le t\le K$ and $m_t\le m\le N_K$, test all $m$-sets in the prefix of size $N_{\min(K,\lfloor cm/t^4\rfloor)}$. Since $\ln N_s\le C_1s$ for all $s\ge t_0$, there are at most $\exp(C_1c m^2/t^4)$ candidate sets. Choose $c>0$ with $C_1c\le a/4$, then increase $t_0$ to ensure $\lfloor cm_t/t^4\rfloor\ge t$. The total conditioned chance of failure is at most
$$
 2\sum_{t\ge t_0}\sum_{m\ge m_t}\exp(-a m^2/(4t^4))<1.
$$
Indeed $m^2\ge m_t^2+m_t(m-m_t)$ and $m_t/t^4$ grows exponentially in $t$. This bound holds for every finite $K$. Choose a successful coloring at each $K$ and take a diagonal subsequence stabilizing each individual edge. Every required prefix and every tested vertex set is finite and its requirement holds eventually on that subsequence. The limiting coloring has both properties.

The lower witnesses alone concern compatibility of the classical lower bound across scales. The arbitrary-subset and per-color upper estimates require controlling clique counts after conditioning on *all* those witnesses. Laplace-transform comparison extends the same proof to the counts of all ordered patterns. A related unconditioned threshold concerns the largest subset on which an extra vertex can be attached. [Ordered patterns in the same prefixes](ORDERED_UNIVERSAL_PREFIXES.md) · [Threshold for an admissible star](RANDOM_STAR_THRESHOLD.md)
