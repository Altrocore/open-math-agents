# A selective extraction obstruction at the Spencer order

Write $M_h=R(h,h)-1$ and use natural logarithms. Fix $b>\sqrt2$ and put
$$
n_h=\left\lfloor\frac{\sqrt2}{e}h2^{h/2}
       \exp\!\left(-\frac{(3/2)\ln h+2}{h}\right)\right\rfloor .
$$
There is a constant $C_b>0$ such that for every sufficiently large $h$ there is a red–blue coloring on $n_h$ vertices with no monochromatic $K_h$ and the following property. For every integer $2\le t\le h$, every induced subset of order $m$ with
$$
\max\{b^t,C_bht\}\le m\le n_h
$$
contains both a red and a blue $K_t$.

The earlier nested construction gives an infinite coloring with clique counts on subsets down to the Spencer order at index $t$ when $m\ge Cht^4$. For $m\ge b^t$ with $b>\sqrt2$ fixed, the stronger one-color probability estimate allows the smaller cutoff $C_bht$. The proof here treats one finite host at a time and only requires one clique in each color. [Nested witnesses](NESTED_RAMSEY_WITNESSES.md) · [One-color avoidance estimate](AVOIDANCE_ENTROPY.md#coupling-two-densities)

## Conditioning at the host index

Start with independent fair colors on $[n_h]$. Forbid the event $B_Q$ that an $h$-set $Q$ is monochromatic. Each event has probability $p_h=2^{1-\binom h2}$. Give it local-lemma weight $x_h=2p_h$ and join events sharing an edge variable. At each edge the total weight is
$$
W_h=x_h\binom{n_h-2}{h-2}=O(h^{-2}).
$$
The Stirling estimate at this order gives
$$
h^2\binom{n_h-2}{h-2}2^{-\binom h2}\ \longrightarrow\frac{1}{2\sqrt{2\pi}}.
$$
Hence the weight of the events neighboring any one constraint is at most $\binom h2 W_h=1/\sqrt{2\pi}+o(1)<1/2$. Their product of factors $1-x_h$ is at least one minus their weight sum. The local lemma gives positive probability to the host avoidance condition $\mathcal C$. [Stirling calculation at the Spencer order](ROBUST_SPENCER.md#applying-the-criterion)

For an event $F$ determined by the edges of a fixed $m$-set, the local-lemma conditioning bound gives
$$
\Pr(F\mid\mathcal C)
\le \Pr(F)\prod_{Q:\,B_Q\text{ shares an edge variable with }F}(1-x_h)^{-1}
\le \Pr(F)\exp[O(m^2/h^2)].
$$
For the first inequality, first condition on avoidance of the constraints using none of the indicated edge variables. Their joint avoidance is independent of $F$. The local-lemma induction bounds the probability of each remaining constraint, conditional on avoidance of any preceding constraints, by $x_h$. For the second inequality, the sum of the remaining weights is at most $\binom m2 W_h$ and $-\ln(1-x_h)\le2x_h$ for large $h$. [Conditioning bound in the nested construction](NESTED_RAMSEY_WITNESSES.md#conditioning-on-the-nested-prefixes)

## All tested subsets

The one-color estimate gives a constant $c_b>0$ such that when $m\ge b^t$ and $t$ is sufficiently large, the probability of no red $K_t$ on a fixed $m$-set is at most $\exp(-c_bm^2/t)$. It applies with any fixed $0<\delta<\log_2 b-1/2$. The blue estimate is identical. Here $m\ge C_b ht$ also grows with $h$. For the finitely many smaller $t$ beyond the estimate's range, the same bound, with a reduced $c_b$, follows by packing $\Omega_t(m^2)$ edge-disjoint $K_t$ supports. Indeed, a maximal packing covers all candidate supports by edge intersections, and each chosen support meets at most $\binom t2\binom{m-2}{t-2}$ candidates in an edge. The clique events on the chosen supports are independent. [One-color bound](AVOIDANCE_ENTROPY.md#coupling-two-densities)

Since $t\le h$, the conditioning cost is $o(m^2/t)$ uniformly. Thus for either color the conditional miss probability is at most $\exp[-c_bm^2/(2t)]$ for large $h$. For each $t$ it suffices to test the smallest eligible integer $m$. If there is none, the assertion at this $t$ is vacuous. There are at most $n_h^m$ subsets to test. Use $\ln n_h\le h$ and choose $C_b\ge 4/c_b$ to get
$$
n_h^m\exp[-c_bm^2/(2t)]\le\exp[-c_bm^2/(4t)].
$$
This bound is summable over the at most $h$ tested integers and the two colors, with total tending to zero. A conditioned coloring exists with all the claimed properties.

## The logarithmic endpoint and actual Ramsey orders

For each fixed $0<\alpha<\ln(\sqrt2)/\ln b$, the result applies at $m=\lfloor b^t\rfloor$ simultaneously for
$$
\frac{\ln h+\ln\ln h}{\ln b}+O_b(1)\le t\le\alpha h,
$$
where the constant added at the lower endpoint is chosen sufficiently large. To account for the floor, apply the theorem with a fixed base strictly between $\sqrt2$ and $b$, and use that $b^t/t$ increases for large $t$. In particular this range includes $t=\lfloor\sqrt h\rfloor$.

The endpoint is sharp to within an additive constant for the conclusion requiring both colors in every tested set. In any coloring on $n_h$ vertices, greedily remove $2t-3$ disjoint monochromatic cliques of size $\lfloor h/4\rfloor$, using $R(j,j)\le4^{j-1}$. For $2\le t\le h$ the removals cost only $O(h^2)$ vertices, so the bound continues to apply. At least $t-1$ of the cliques share a color. Their union has order $(t-1)\lfloor h/4\rfloor$ and excludes $K_t$ in the opposite color, because such a clique uses at most one vertex from each part. This gives a counterexample at every $m\le(t-1)\lfloor h/4\rfloor$ to the assertion that all $m$-sets contain both colors. At $m=\lfloor b^t\rfloor$ this includes $t$ below the displayed logarithmic endpoint by a sufficiently large constant.

There is a consequence for any proposed universal transfer from approximately maximal hosts. Fix $\varepsilon>0$ and $b>\sqrt2$. Suppose that for all sufficiently large $h$, every $h$-avoiding host of order at least $e^{-\varepsilon h}M_h$ has an induced subset of order $\lfloor b^{\lfloor\sqrt h\rfloor}\rfloor$ avoiding monochromatic $K_{\lfloor\sqrt h\rfloor}$. Then
$$
\liminf_{h\to\infty}M_h^{1/h}\ge\sqrt2\,e^\varepsilon.
$$
Otherwise, along a subsequence there would be a fixed exponential gap between $M_h^{1/h}$ and $\sqrt2\,e^\varepsilon$. The constructed orders on that subsequence satisfy $n_h\ge e^{-\varepsilon h}M_h$, but every subset of the specified order contains cliques of both colors. This contradicts the proposed transfer. The argument leaves open whether such extraction holds in exact maximizers or in a selectively chosen family of hosts.
