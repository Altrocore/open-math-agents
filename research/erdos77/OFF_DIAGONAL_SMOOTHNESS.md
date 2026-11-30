# Consecutive Ramsey numbers when the clique sizes separate

Write $R(k,\ell)$ for the least order forcing a red $K_k$ or a blue $K_\ell$. Put $r=k-1$ and $D=\ell/r$. All logarithms are natural.

**Theorem.** Uniformly in integers $k\ge2$ as $D\to\infty$,
$$
0\le\frac{R(k,\ell+1)}{R(k,\ell)}-1\le D^{-1+o(1)}.                      \tag{1}
$$
For each $\epsilon>0$, the upper bound $D^{-1+\epsilon}$ therefore holds for all sufficiently large $D$, with the threshold independent of $k$. The exponent $1$ is sharp. On every window $rD\le j<rD^\beta$ with fixed $\beta>1$, the harmonic-weighted mean of $(j/r)\log(R(k,j+1)/R(k,j))$ tends to $1$ as $D\to\infty$.

There is also a statement about the colorings themselves. Let $k\ge3$ and let a coloring on $n$ vertices avoid a red $K_k$ and a blue $K_{\ell+1}$. If $\log n=(1+o(1))r\log D$, its red edge density lies between $(1-o(1))/D$ and $D^{-1+o(1)}$. This includes every critical coloring and each of its induced subgraphs with logarithmic order $(1-o(1))\log n$.

## The density estimate

The size estimate used below is
$$
\log R(k,\ell)=(1+o(1))r\log D.                                          \tag{2}
$$
For $k\to\infty$ the lower bound is Bradač's Theorem 1.3, whose hypotheses allow $k$ and $\ell/k$ to tend independently to infinity. The binomial upper bound gives the reverse inequality. For each fixed $k\ge3$, Theorem 1.1 gives $\log R(k,\ell)=(k-1+o(1))\log\ell$ by the same upper bound, and $R(2,\ell)=\ell$. These cases imply (2) along every sequence $D\to\infty$ by passing to subsequences where $k$ is fixed or tends to infinity. Replacing $\ell$ by $\ell+1$ has the same effect. [Bradač, *Off-diagonal Ramsey numbers*, Theorems 1.1 and 1.3](https://arxiv.org/html/2605.28793v3#S1)

In any coloring with the stated exclusions, write $p=\bar d_R/n$ for the average red degree divided by $n$. For positive integers $s+t=k$ and $q\ge1$, put $X=R(s,\ell+1)$ and $Y=R(t,\ell+1)$. Dependent random choice gives
$$
p^q\le X/n+n^{s-1}(Y/n)^q.                                               \tag{3}
$$
Indeed, choose $q$ vertices independently with replacement. Their common red neighborhood has expected size at least $np^q$ by convexity. The expected number of its $s$-sets having fewer than $Y$ common red neighbors in the whole graph is at most $\binom ns(Y/n)^q$. Delete one vertex from each such set. The surviving set contains no red $K_s$, since its $Y$ common neighbors would contain a red $K_t$ and make a red $K_k$. It contains no blue $K_{\ell+1}$, so its size is less than $X$. Taking expectations yields (3). This is the finite estimate used in the fixed-$k$ ratio proof. [*On the ratio of $R(k,\ell)$ and $R(k,\ell+1)$*, equation (3)](https://cdn.openai.com/pdf/6dc7175d-d9e7-4b8d-96b8-48fe5798cd5b/Ramsey.pdf)

First let $k,D\to\infty$, and assume $\log_D n=(1+o(1))k$. Fix $0<x<1$ and $\eta>0$. Take $s=\lfloor xk\rfloor$, $t=k-s$ and $q=\lceil(1+\eta)k\rceil$. The binomial upper bounds imply
$$
\log_D X\le(x+o(1))k,\qquad \log_D Y\le(1-x+o(1))k.
$$
In (3) the first term is at most $D^{-(1-x-o(1))k}$. The second is at most $D^{-(x\eta-o(1))k^2}$. Taking $q$th roots gives $p\le D^{-(1-x)/(1+\eta)+o(1)}$. Both parameters can be chosen arbitrarily small before taking the limit, proving $p\le D^{-1+o(1)}$. For fixed $k\ge3$, each vertex has fewer than $R(k-1,\ell+1)=O_k(\ell^{k-2})$ red neighbors, and $n=\ell^{k-1+o(1)}$ suffices for the same conclusion.

For the lower bound, suppose $p\le(1-\delta)/D$ along a sequence, for some fixed $\delta>0$. Fix $\epsilon>0$ so small that $(1+2\epsilon)(1-\delta)\le1-\delta/2$. At current order $i$, delete a vertex whenever its red degree exceeds $(1+\epsilon)pi$. By summing the degrees removed from the original $pn^2/2$ edges, the final set $V'$ has order $u\ge n\sqrt{\epsilon/(1+\epsilon)}$. Indeed, deletion down to $u$ would spend more than $(1+\epsilon)p(n^2-u^2)/2$ edges if any vertex was deleted. Here $n/\ell\to\infty$ for $k\ge3$, so $p>0$ and $u/\ell\to\infty$.

Choose a largest blue clique $B$ in $V'$ of order $b\le\ell$. The total red incidences into $B$ are at most $(1+\epsilon)pbu$, by the maximum-degree bound. A positive fraction (depending on $\epsilon$) of $V'\setminus B$ therefore has at most $m=\lfloor(1+2\epsilon)p\ell\rfloor\le(1-\delta/2)r$ red neighbors in $B$. For a fixed signature $S\subseteq B$ of red neighbors, the vertices having this signature can have no blue clique longer than $|S|$, since adjoining $B\setminus S$ would enlarge $B$. Each such signature with $|S|\le m$ accounts for fewer than $R(k,m+1)\le\exp(O(r))$ vertices. There are at most $\sum_{j\le m}\binom{\ell}{j}\le\exp(m\log D+O(r))$ signatures, using $\binom{\ell}{j}\le(\mathrm e\ell/j)^j$ for $j\ge1$ and $j\log(r/j)=O(r)$. Consequently $\log u\le(1-\delta/2)r\log D+O_\epsilon(r)$, contradicting the assumed order. This proves $p\ge(1-o(1))/D$. The usual edge density $2e_R/[n(n-1)]=pn/(n-1)$ has the same bounds. This count refines the maximum-clique signature argument used in the classical sparse homogeneous-set theorem. [Erdős and Szemerédi, *A Ramsey type theorem*, proof of Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf)

## From density to jumps, and sharpness

Let $N=R(k,\ell+1)-1$ and $M=R(k,\ell)$ and take a critical coloring on $N$ vertices. Every blue neighborhood has at most $M-1$ vertices, so every red degree is at least $N-M$. Thus $M\ge N(1-p)$ and
$$
\frac{R(k,\ell+1)}{R(k,\ell)}-1
\le \frac{p+1/N}{1-p}.
$$
Formula (2) makes the density bound applicable. For $k\ge3$ the $1/N$ term is negligible, proving (1). For $k=2$ the left side is exactly $1/\ell$.

Fix $\beta>1$ and let $u=\lceil rD\rceil$, $v=\lfloor rD^\beta\rfloor$. Telescoping and (2) give
$$
\sum_{j=u}^{v-1}\log\frac{R(k,j+1)}{R(k,j)}
=(\beta-1+o(1))r\log D
=(1+o(1))\sum_{j=u}^{v-1}\frac rj.
$$
This proves the asserted mean. In each such window some $j$ has relative increment at least $(1-o(1))r/j$, ruling out any uniform improvement of the exponent in (1). Another consequence of (1) is $R(k,\ell+h)/R(k,\ell)=1+o(1)$ throughout $0\le h\le D^{1-\epsilon}$ for any fixed $0<\epsilon<1$, by summing the pointwise bound with $\epsilon/2$ in its exponent.

Divergence of the aspect ratio is necessary for this assertion of uniform one-step convergence over a whole region. For every fixed $C\ge1$ there exist fixed $B>C$ and $\eta_C>0$ such that, for every sufficiently large $k$, some $\lceil Ck\rceil\le j<\lfloor Bk\rfloor$ has $R(k,j+1)/R(k,j)\ge1+\eta_C$. Indeed, $\log R(k,\lceil Ck\rceil)\le(h_C+o(1))k$ with $h_C=(1+C)\log(1+C)-C\log C$. Choose $B$ above the aspect threshold of Bradač's Theorem 1.3 for exponent $1/2$ and so large that $\tfrac12\log B>h_C+1$. Telescoping the ratios up to $\lfloor Bk\rfloor$ proves the claim.

There is a single finite constant bounding $R(k,j+1)/R(k,j)$ over **all** $2\le k\le j$. At sufficiently large aspect this follows from (1). On $1\le j/k\le B_0$ for any fixed $B_0$, the ordinary diagonal lower bound gives $N=R(k,j+1)-1\ge2^{(1/2-o(1))k}$. A critical coloring has no homogeneous set larger than $j=O_{B_0}(\log N)$. The Erdős–Szemerédi theorem bounds its blue density below by a positive constant depending only on $B_0$ (if it tended to zero, the guaranteed homogeneous set divided by $\log N$ would tend to infinity). The blue neighborhood of a vertex of at least average blue degree has fewer than $R(k,j)$ vertices. This bounds the ratio on that range for large $k$, and only finitely many remaining pairs on the range have bounded $k$.

For a concrete comparison, a positive fraction of all $k\le j<105k$ satisfy $R(k,j+1)/R(k,j)>1.003$ for every sufficiently large $k$. To see the endpoint lower bound, color $N=\lfloor31^{k/2}\rfloor$ vertices independently with red edge probability $1/31$. The red $K_k$ expectation is at most $31^{k/2}/k!$, and the blue $K_{105k}$ expectation tends to zero since $105\log(31/30)>\log31$. Thus $R(k,105k)>N$. The upper bound $R(k,k)\le3.8^{k+o(k)}$ gives a logarithmic mean of at least $\log(\sqrt{31}/3.8)/104-o(1)>\log(1.003)$ per step. The uniform upper bound on each step forces a positive fraction above the stated level. [Gupta, Ndiaye, Norin and Wei, *Optimizing the CGMS upper bound on Ramsey numbers*](https://arxiv.org/html/2407.19026v2)

## A quantitative test near the diagonal

Set $A_+,A_-$ to the upper and lower limits of $n^{-1}\log R(n,n)$. Write $A_\pm(\lambda)$ for the corresponding limits of $n^{-1}\log R(\lfloor\lambda n\rfloor,n)$. For $0<\delta<1/2$, set $\lambda=1-\delta$ and $h(z)=-z\log z-(1-z)\log(1-z)$. Then
$$
A_+(\lambda)-A_-(\lambda)\ \ge\
A_+-A_- -\min\{\delta A_+,\,h(\delta)-\tfrac12h(2\delta)\}.               \tag{4}
$$
In particular, existence of an exponential limit at aspect $9:10$ would bound the ratio of the diagonal upper and lower roots by $1.077757$. Existence along any sequence of fixed aspects tending to $1$ implies existence on the diagonal.

For the finite comparison write $N=R(n,n)-1$, $r_0=n-1$. In any avoiding coloring on $N$ vertices label each vertex by a color in which its degree is at least $(N-1)/2$. Adding a vertex with these labels as its incident colors must create a monochromatic $K_n$. The other $r_0$ vertices form a clique $C$ whose members all have the required degree in its color. The mean number of same-color neighbors in $C$, over all $N$ vertices, is at least $r_0(N-1)/(2N)$. The piecewise-linear interpolation of $\binom{x}{j}$ from nonnegative integer arguments is convex. Averaging the common neighborhoods of the $j$-subsets of $C$ therefore gives
$$
R(n-j,n)-1 \ \ge\
N\frac{\binom{\lfloor r_0(N-1)/(2N)\rfloor}{j}}{\binom{r_0}{j}}.
$$
The common neighborhood avoids a clique of size $n-j$ in the selected color and a clique of size $n$ in the other. With $j=n-\lfloor\lambda n\rfloor$, Stirling's formula yields $A_+(\lambda)\ge A_+ -h(\delta)+\tfrac12h(2\delta)$. Also $A_+(\lambda)\ge\lambda A_+$ by the smaller diagonal, since $\lfloor\lambda n\rfloor$ takes every sufficiently large integer value, and $A_-(\lambda)\le A_-$ by the larger diagonal. Combining these inequalities proves (4). The off-diagonal smoothness in (1) gives no fixed-ray limit in this neighborhood.

## Why control far from the diagonal cannot suffice by itself

Here is an integer comparison table even having fixed-aspect exponential limits at **all** aspects beyond any prescribed $C>1$. Put $r=\min(k-1,\ell-1)$, $s=\max(k-1,\ell-1)$ and $B=\binom{r+s}r$. For $r\ge1$ take
$$
J=\min\{1,(s/r-1)/(C-1)\},\quad f(r)=\sin(\log\log(r+3)),\quad
W=(r-1)[c+\varepsilon(f(r)+(1-f(r))J)]
$$
with $c=1/4$ and sufficiently small $\varepsilon>0$ depending only on $C$. Define $T(k,\ell)=\lceil B e^{-W}\rceil$ and put $T=1$ when $r=0$.

This table is nondecreasing in each coordinate and satisfies the Pascal upper inequality. Indeed $r|f'(r)|\le1$. On $1\le s/r\le C$, the long-coordinate derivative of $W$ belongs to $[0,2\varepsilon/(C-1)]$, and it is zero past that cone. The short-coordinate derivative differs from $c$ by at most $\varepsilon(2+2C/(C-1))$ everywhere the derivative exists. Choose $\varepsilon$ so this short derivative lies between $0$ and $\log2$, and the long derivative is below $\log(1+1/(C+1))$. These bounds are smaller than the respective one-step log increases of $B$ while $W$ varies. Piecewise integration and symmetry give monotonicity of $Be^{-W}$, including at the diagonal. Since $W$ is itself nondecreasing, the binomial Pascal identity gives the upper inequality, preserved by rounding up. The boundary $r=1$ has $W=0$.

For $s/r\ge C$ the penalty is simply $(c+\varepsilon)(r-1)$. Thus Stirling's formula gives exponential limits at every fixed aspect at least $C$, including at the boundary by continuity. As $\ell/(k-1)\to\infty$ the relative increment is even $(1+o(1))(k-1)/\ell$: the unrounded binomial gives this exactly, and the rounding error is $O(1/T)=o((k-1)/\ell)$ for $r\ge2$, while $r=1$ is exact. On the diagonal the logarithmic rate is $2\log2-c-\varepsilon f(r)+o(1)$ and oscillates. This example concerns scalar data. A proof for the actual Ramsey sequence would require additional information linking off-diagonal values to the near-diagonal regime.
