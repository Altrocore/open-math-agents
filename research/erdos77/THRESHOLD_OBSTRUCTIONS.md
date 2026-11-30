# What the sampling criterion requires at large clique sizes

Use the notation of the [sampling stability proof](SAMPLING_STABILITY.md). Thus $R_k=R(k,k)$, $M_k=R_k-1$, and $h_k$ is the minimum number of monochromatic $k$-cliques at order $R_k$. For a largest $k$-avoiding coloring let $T_k$ be the minimum top-clique count. Write $I_k=T_k/2^{k-1}$ for the fair-extension mean and $O_k$ for the mean after restricting a minimizing $(k+1)$-extremizer to $R_k$ uniformly chosen vertices. A sufficient condition for the Ramsey limit to equal two was $A_n\to0$, with

$$
 e_k=\frac1k\ln\frac{O_k+I_k}{2h_k},\qquad A_n=\frac1n\sum_{3\le k<n}e_k .
$$

## A necessary condition in terms of the true threshold minimum

Write $m=M_k,\ N=M_{k+1},\ t=m-k+2$. For every $k\ge3$,

$$
 O_k\ \ge\ \mathrm e^{-1}
    \min\left(2^k h_{k+1},\,h_k+\lfloor t/k\rfloor\right).             \tag{1}
$$

If $A_n\to0$, then for each fixed $0<\epsilon<2$, the indices with $h_k<(2-\epsilon)^k$ have natural density zero. This is an additional open requirement imposed by the sampling method.

For (1), every set of $m+1+d$ vertices contains at least $h_k+d$ monochromatic $k$-cliques. Delete vertices one at a time, choosing a vertex on an existing clique at each step. Each deletion removes at least one, and at least $h_k$ survive at the threshold. Set $d=\lfloor t/k\rfloor$, $s=m+1+d$. The probability that a fixed $k$-clique in $s$ vertices survives a uniform restriction to $m+1$ vertices is

$$
 \prod_{i=0}^{k-1}\left(1+\frac{d}{m+1-i}\right)^{-1}\ge \exp(-kd/t)\ge\mathrm e^{-1}.
$$

If $N\ge s$, first restrict to $s$ vertices and apply the deletion bound. If $N<s$, the restriction probability from $N$ is at least as large. Before restriction there are $T_{k+1}\ge 2^k h_{k+1}$ cliques by fair extension. This proves (1). [Finite deletion lemma in Lean](ThresholdDeletion.lean)

Here is a quantitative version. With $a=\ln 2$, $u_k=(a-k^{-1}\ln h_k)_+$ and an absolute implicit constant,

$$
 A_n\ \ge\ \frac{1}{n(n-1)}\sum_{k=3}^{n-1} k u_k
                -O\!\left(\frac{\ln n}{n}\right).                    \tag{2}
$$

In the lower-bound proof of the sampling criterion, use $O_k/h_k\le2\exp(k e_k)$. The product estimate there now gives $k^{-1}\ln M_k\ge a-A_k-O(\ln k/k)$. The loss comes from summing $\ln 2/j$ up to $k$. Also $h_k+\lfloor t/k\rfloor\ge t/k\ge m/(2k)$ for large $k$, by the exponential lower bound on $m$. Thus (1) gives
$e_k\ge\min(a,k^{-1}\ln M_k)-k^{-1}\ln h_k-O(\ln k/k)$.
Because $e_k,A_k\ge0$, it follows that $e_k+A_k\ge u_k-O(\ln k/k)$. The identity
$n(n+1)A_{n+1}-n(n-1)A_n=n(e_n+A_n)$
proves (2) by summation. If $A_n\to0$, then the unweighted mean of $u_k$ also goes to zero, either from the pointwise inequality by averaging or by discarding an arbitrarily short initial proportion in (2). If $h_k\le c^k$ eventually for some $1\le c<2$, (2) forces $\liminf A_n\ge\frac12\ln(2/c)$. Threshold multiplicity has been studied independently. [Christopherson and Steinhaus](https://doi.org/10.3390/math14193553)

## The two sampling experiments can be distinguished with high probability

Write $\tau$ for the fewest vertices that meet all monochromatic $k$-cliques in the sampled graph. Fair extension has $\tau=1$ identically. In a uniform restriction to $m+1$ vertices from any host of order at least $m+j$, for $j\ge1$ and $1\le d\le m$,

$$
 \Pr(\tau\le d)\ \le\
 \binom{m+1}{d}\prod_{i=1}^{j}\frac{k(d-1+i)}{m+i}.                 \tag{3}
$$

To see this, first sample $m+j$ vertices. Select a monochromatic $k$-clique and branch on the $k$ choices of a vertex to delete. Repeat for $j$ steps. Every avoiding set of size $m+1-d$ survives in at least one leaf, since it omits at least one vertex of each clique. Hence at most $k^j\binom m{d-1}$ such sets occur. A uniform $(m+1)$-subset contains $\binom{m+1}{d}$ candidates. Taking the expectation of their count gives (3). [Finite branching count in Lean](ThresholdBranching.lean)

For every fixed $0<\eta<4$, a random restriction of an actual $(k+1)$-extremizer has $\tau>(4-\eta)k$ except with probability $\exp(-\Omega_\eta(k^2))$, for large $k$ (integer roundings give the same conclusion). Indeed $M_{k+1}-M_k\ge 4k-4$, by applying the consecutive off-diagonal difference bound twice. With $j=4k-4$ and $d=\lfloor(4-\eta)k\rfloor$, the log of (3) is at most $-(j-d)\ln m+O(k\ln k)$, and $\ln m\ge(\ln2/2-o(1))k$. Even without the cited bound, two monochromatic joins give $M_{k+1}-M_k\ge2k-1$: join a red clique of size $k-1$ in blue, then a blue clique of size $k$ in red. [Burr, Erdős, Faudree and Schelp](https://combinatorica.hu/~p_erdos/1989-21.pdf)

There is a positive lower density of indices where the separation is exponential in $k$. At any index with $M_{k+1}\ge m+\lfloor m/(2k)\rfloor$, put $j=\lfloor m/(2k)\rfloor$ and $d=\lfloor m/(8k\ln k)\rfloor$. In (3), the product is at most $(1/2+o(1))^j$ and the log binomial term is at most $(1/8+o(1))m/k$. This gives $\Pr(\tau\le d)\le\exp(-c m/k)$ for an absolute $c>0$. In particular the restriction typically contains at least $d/k$ vertex-disjoint monochromatic cliques, since the union of a maximal disjoint family meets them all. For the density claim, $\ln(M_{k+1}/M_k)$ is bounded above by an absolute constant, its sum through $n$ is at least $(\ln2/2-o(1))n$, and outside the indicated indices its positive contribution is $O(1/k)$ per index. [Conlon, Fox and Sudakov, Lemma 5.5 and its clique corollary](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

Consequently the total variation distance between restriction and fair extension tends to one. Similarity of expected clique counts could still hold. A proof based on coupling the entire colorings to agree with high probability cannot establish it.

## Recovering the size of a host from a noisy one-vertex experiment

There is an alternative experiment that never evaluates $h_k$. Start with any $k$-avoiding host of order $m$ having $T>0$ monochromatic $r$-cliques, where $r=k-1$. Clone a uniform vertex, give the twin edge a fair bit, and independently flip each remaining incident bit with probability $0<p\le1/2$. Write $E(p)$ for the expected number of new $k$-cliques. Fair extension has mean $I=T/2^r$. Exact cloning has mean $J=rT/(2m)$. Then

$$
 \frac{2^r}{m}\frac r2(1-p)^{r-1}
 \ \le\ \frac{E(p)}{I}\ \le\
 \frac{2^r}{m}\left[\frac r2(1-p)^{r-1}+(1+\sqrt p)^{2r}\right].      \tag{4}
$$

To prove it, fix one top clique $C$ of color $c$. If its center lies in $C$, the twin bit must match and none of the other $r-1$ incident bits can flip. For an outside center, let $j$ count the wrong-color edges into $C$. We have $j\ge1$. Once their positions are fixed, the possible centers are all $c$-neighbors of the other $r-j$ vertices of $C$. Those centers contain neither a $c$-clique of size $j+1$ nor an opposite-color $k$-clique, so their number is at most $R(j+1,k)-1\le\binom{r+j}{j}$. A successful outside center contributes $p^j(1-p)^{r-j}$. Summing over wrong positions and adding the nonnegative $j=0$ term gives

$$
 \sum_{j=0}^r\binom rj\binom{r+j}j p^j(1-p)^{r-j}
 =\sum_{i=0}^r\binom ri^2 p^i
 \le (1+\sqrt p)^{2r}.
$$

The identity follows by expanding $\binom{r+j}j=\sum_i\binom ri\binom ji$ and taking the binomial factorial moments. Sum over $C$ to get (4). If $p=1/k^2$, this proves $E(p)/J=1+O(1/k)$ uniformly in the host. With the noisy and exact stars sharing the center and twin bit, the expected size of the symmetric difference of their completed-clique families is also $O(J/k)$. Lost inside-center completions have mean $J[1-(1-p)^{r-1}]$, and gained outside-center completions have mean at most $(T/m)(1+\sqrt p)^{2r}$. On a largest host the expected number of flipped incident edges is $(M_k-1)/k^2$, which grows exponentially.

For the actual minimizing hosts, write $E_k(p)$ for this experiment. Whenever $p_k\to0$ with $p_k>0$, (4) gives the unconditional identity on the exponential scale

$$
 \frac{\ln M_k}{k}=\ln2+\frac1k\ln\!\left(\frac{I_k}{E_k(p_k)}\right)+o(1).
$$

For fixed positive noise the upper log-rate error in (4) is at most $2\ln(1+\sqrt p)$ in the limit. Every exponent $\beta>1/2$ fails in a uniform $O(p^\beta)$ bound over all avoiding hosts. Whether extremal hosts allow an improvement remains open. [Finite-field construction and proof](NOISY_SHARPNESS.md)

A sufficient route that does not use threshold multiplicity consists of the following two estimates:

1. $\displaystyle\limsup_{n\to\infty}\frac1n\sum_{k=3}^{n-1}\frac{\ln(O_k/I_k)}k\le0$.
2. For every fixed $p$ in some sequence decreasing to zero, $\displaystyle\limsup_{k\to\infty}\frac1k\ln(I_k/E_k(p))\le0$.

For the lower bound in this route, repeat the product calculation with $I_k$ as the reference count. The relation $T_{k+1}=2^k I_{k+1}$ is exact. Since $I_k\ge1$ at true extremal order, summation by parts bounds the contribution of $\ln I_{k+1}-\ln I_k$ below by a fixed constant. The first estimate gives $\liminf R_k^{1/k}\ge2$. For each fixed $p$, the upper bound in (4) and the second estimate give $\limsup R_k^{1/k}\le 2(1+\sqrt p)^2$. Take $p\downarrow0$. Both estimates for actual extremizers remain unproved.

At $k=4$ the distinction between threshold optimization and star optimization is already exact. The unique four-avoiding coloring on 17 vertices is the Paley coloring up to isomorphism. Of its $2^{17}$ possible one-vertex extensions, the minimum contains 12 monochromatic four-cliques (attained 3,026 times) and the mean is 17. The unrestricted minimum on 18 vertices is nine. Thus a threshold minimizer at this index can never arise by extending a largest avoiding coloring by one vertex. [Threshold value and uniqueness, Theorem 1 and Table 1](https://www.cs.rit.edu/~spr/PUBL/paper40.pdf) · [Finite replay](verify_threshold_obstructions.py)

Below the threshold one can prescribe the count over a large interval while preserving the exponential growth rate of the order. [Construction for every count up to $k^{Dk}$](PRESCRIBED_COUNTS_LARGE.md)
