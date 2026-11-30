# Counting labeled graphs with no large clique

Let $F_k(n)$ be the number of graphs on $[n]$ with no $K_k$, and put $M=\binom n2$. Uniformly for integers $2\le k\le n$,

$$
\left(1-\frac1{k-1}\right)M
\ \le\ \log_2 F_k(n)
\le\ \left(1-\frac1{k-1}\right)M+O\!\left(\frac{M}{\ln n}\right). \tag{1}
$$

Consequently, along **every** sequence $2\le k=o(\ln n)$,

$$
M-\log_2 F_k(n)=(1+o(1))\frac{M}{k-1}.
$$

The relative error here concerns the number of missing bits in the logarithm. The same argument gives a probability estimate at every fixed edge density $P\in(0,1)$. Set $c_P=-\ln(1-P)$ and $D_P(n,k)=-\ln\Pr(G(n,P)\text{ contains no }K_k)$. Then

$$
\frac{c_PM}{k-1}-O_P\!\left(\frac M{\ln n}\right)
\ \le\ D_P(n,k)\ \le\ \frac{c_PM}{k-1}. \tag{2}
$$

## Integrating the cost of deleting cliques

Write $T_k(X)$ for the smallest number of edges whose removal destroys every $K_k$ of $X$. There is a finite inequality

$$
D_P(n,k)\ \ge\ \int_0^P \frac{\mathbb E T_k(G(n,p))}{p(1-p)}\,dp. \tag{3}
$$

To see this, draw $Y$ from $G(n,P)$ conditioned on containing no $K_k$. Expose its edges in a fixed order. At each position $i$ write $t_i$ for the conditional edge probability given the past, and draw the edge using $U_i\le t_i$, with $U_i$ independent uniform on $[0,1]$. For every $p$, the positions with $U_i\le p$ form $X_p\sim G(n,p)$. Removing $E(X_p)\setminus E(Y)$ destroys all its $K_k$, giving

$$
\sum_i\mathbb E(p-t_i)_+\ \ge\ \mathbb E T_k(X_p).
$$

The relative entropy chain rule gives $D_P(n,k)=\sum_i \mathbb E d_P(t_i)$, where $d_P(t)=t\ln(t/P)+(1-t)\ln((1-t)/(1-P))$. Since $d_P(P)=d'_P(P)=0$ and $d''_P(t)=1/[t(1-t)]$, integration gives

$$
d_P(t)=\int_0^P\frac{(p-t)_+}{p(1-p)}\,dp+
       \int_P^1\frac{(t-p)_+}{p(1-p)}\,dp .
$$

The formula extends to $t=0,1$ by continuity. Retaining the first integral and interchanging the nonnegative integrals and expectations proves (3). At $P=1/2$, conditioning instead on *both* colors avoiding $K_k$ gives twice the right side of (3). Indeed the second integral, under $p\mapsto1-p$, bounds the deletions in the blue graph formed by $U_i>1-p$. This integrates the single-density bound in the companion note. [Entropy of Ramsey colorings](AVOIDANCE_ENTROPY.md)

## A uniform estimate inside the integral

Put $L=\ln n$, take $n^{-1/8}\le p\le P$ and let $\ell=\lfloor L/(2\ln(1/p))\rfloor$. Then $4\le\ell=O_P(L)$. With $B=\binom{\ell}{2}$ and $b=B-\mathrm{ex}(\ell,K_k)$, we claim, uniformly over these $p$ and all $k$, that

$$
\mathbb E T_k(G(n,p))\ \ge\ (1-O_P(1/L))\,pM\,\frac bB. \tag{4}
$$

Let $Z$ count the $\ell$-cliques and $\mu=\mathbb EZ$. Given that an edge $e$ is present, the number $Z_e$ of these cliques through $e$ has mean $m=\mu B/(pM)$. Two independent uniform $\ell$-sets through $e$ have probability at most $(2\ell^2/n)^i$ to share at least $i$ other vertices, by the union bound. If they share exactly $i$, the conditional joint clique probability divided by the product of the conditional probabilities is $p^{-i(i+3)/2}$. Their overlaps therefore give

$$
\frac{\mathrm{Var}(Z_e\mid e\text{ present})}{m^2}
\le \sum_{i=1}^{\ell-2}\left(\frac{2\ell^2}n p^{-(\ell+1)/2}\right)^i
=O_P(L^2 n^{-11/16}).
$$

Here $(\ell+1)\ln(1/p)/2\le L/4+L/16$. Call a present edge heavy if $Z_e>(1+1/L)m$. On that event $Z_e\le(L^2+L)(Z_e-m)^2/m$. Thus the expected sum of $Z_e$ over heavy edges is at most $O_P(L^2 n^{-11/16})(L^2+L)B\mu=o(\mu/L)$. Discard every $\ell$-clique incident to a heavy edge. Each surviving clique demands at least $b$ deletions by Turán's theorem, while each deleted edge can serve at most $(1+1/L)m$ surviving cliques. Taking expectations proves (4). This rooted truncation is also used by Krivelevich, Sudakov, Vu and Wormald. [Lemma 2.2 of *On the probability of independent sets in random graphs*](https://www.math.tau.ac.il/~krivelev/probind.pdf)

Write $r=k-1$. In a balanced $r$-partition of $\ell$ vertices, the internal pair count is $b$. Cauchy–Schwarz, allowing empty parts, gives

$$
\frac bB\ge \frac{\ell/r-1}{\ell-1}
=\frac1r-\frac{1-1/r}{\ell-1}
\ge \frac1r-\frac{4\ln(1/p)}{L}.
$$

For the final inequality use $\ell-1\ge L/(4\ln(1/p))$, which holds because $L/(2\ln(1/p))\ge4$. Combine (3) and (4) and integrate from $n^{-1/8}$ to $P$. The leading integral of $1/(1-p)$ is $c_P+O(n^{-1/8})$, and $\int_0^P \ln(1/p)/(1-p)\,dp<\infty$. This proves the lower bound in (2). For the upper bound, a balanced $r$-partition of $[n]$ has at most $M/r$ internal pairs, since a random uniform assignment of parts has that mean and balancing minimizes the count. Requiring every internal pair to be absent has probability at least $(1-P)^{M/r}$ and rules out $K_k$. Taking $P=1/2$ proves (1), including fixed $k$ with its denominator $k-1$.

The uniform additive error in (2) has the correct order when $k$ ranges over all integers up to $n$. For $k=\lceil2\ln n/\ln(1/P)\rceil$, the expected number of $K_k$ is at most $P^{-k/2}/k!=o(1)$, so $D_P(n,k)=o(1)$ while $c_PM/(k-1)=\Theta_P(M/\ln n)$.

## Prior results and the diagonal Ramsey scale

For fixed $k$, Erdős, Kleitman and Rothschild obtained the logarithmic count. Mousset, Nenadov and Steger established the error $o(n^2/k)$ for growing $k\le\frac12(\log n)^{1/4}$. Balogh, Bushaw, Collares, Liu, Morris and Sharifzadeh proved typical $(k-1)$-partiteness for $k-1\le(\log n)^{1/4}$. Balogh and Samotij extended that structural conclusion to $k-1\le\log n/(121\log\log n)$. Equation (1) gives a logarithmic count up to $k=o(\ln n)$. Typical partiteness throughout this larger range would be a stronger conclusion. [Erdős–Kleitman–Rothschild](https://www.renyi.hu/~p_erdos/1976-03.pdf) · [Mousset–Nenadov–Steger](https://arxiv.org/abs/1312.1143) · [Balogh and coauthors](https://arxiv.org/abs/1406.6961) · [Balogh–Samotij, Theorem 1.2](https://www.math.tau.ac.il/~samotij/papers/efficient-containers-revised.pdf)

Bohman, Michelen and Mubayi study the largest induced $K_{r+1}$-free vertex set of $G(N,1/2)$. Their Theorem 1 gives much finer concentration for $r=o(\log\log N/\log\log\log N)$. Equation (1) gives the first-order size $(2+o(1))r\log_2 N$ with high probability whenever $1\le r=o(\ln\ln N)$. For the upper bound, fix $\varepsilon>0$ and take $m=\lceil(2+\varepsilon)r\log_2 N\rceil$. The expected number of eligible $m$-sets is at most $N^m 2^{-(1-o(1))\binom m2/r}=o(1)$, since $r=o(\ln m)$. For the lower bound partition the host into $r$ almost equal blocks. Each block contains, with probability tending to one, an independent set of at least $(2-\varepsilon)\log_2 N$ vertices by the classical random-graph independence number estimate, since $\ln(N/r)\sim\ln N$. The expected fraction of failing blocks tends to zero, so their fraction tends to zero in probability. The union of one independent set per successful block is $r$-partite. [Bohman–Michelen–Mubayi, Theorem 1 and introduction](https://arxiv.org/html/2603.16454v1)

At $n=R(k,k)-1$ one has $\ln n=\Theta(k)$ by the classical exponential bounds. Here the error in (1) has the same order as the leading one-color entropy loss. For $\ln n/k>(\ln2)/2$ with a fixed gap the companion note gives a positive two-color entropy loss of order at least $M/k$. Such a loss still allows a nonempty family of two-color witnesses, so determining the last order at which one exists needs an additional argument. [Two-color counting bound and the Ramsey root criterion](AVOIDANCE_ENTROPY.md)

## A fixed factor above the Spencer scale

Let $\eta>0$ be fixed and $n\ge n_0=\lceil(1+\eta)(\sqrt2/e)\,k2^{k/2}\rceil$. For a fair coloring let $D_R$ be minus the natural log of the probability of no red $K_k$, and let $D_{RB}$ be its two-color counterpart. As $k\to\infty$, uniformly over these orders,

$$
\liminf\frac{k^3 D_R}{M}\ge 4\ln(1+\eta),\qquad
\liminf\frac{k^3 D_{RB}}{M}\ge 8\ln(1+\eta). \tag{5}
$$

Take $0<a<2\ln(1+\eta)$, $p=\tfrac12e^{-a/k}$, $\ell=k$ and $h=k-2$. We refine the rooted overlap bound used in (4). If $I$ is the number of shared vertices outside the two fixed endpoints, the contribution with $I=i\ge1$ to the normalized second moment is at most

$$
A_i=\frac{\binom hi^2}{\binom{n-2}i}\,p^{-i(i+3)/2},
$$

since the binomial ratio is $\mathbb E\binom I i$. Every $A_i$ decreases with $n$, so evaluate at $n_0$. For $i\le3h/4$ the original union bound gives $A_i\le[(2k^2/n_0)p^{-(3h/4+3)/2}]^i$. The bracket is $\exp[-(\ln2)k/8+O(\ln k)]$. For $3h/4\le i<h$,

$$
\frac{A_{i+1}}{A_i}
=\frac{(h-i)^2 p^{-i-2}}{(i+1)(n_0-2-i)}
\ \ge\ \exp[(\ln2)k/4-O(\ln k)].
$$

The sum of the upper tail is therefore at most $2A_h$ for large $k$. The endpoint is $A_h=1/m_0$, where $m_0=\binom{n_0-2}{k-2}p^{\binom k2-1}$ is the mean number of $k$-cliques through a present edge at order $n_0$. Stirling's formula gives $\ln m_0=[\ln(1+\eta)-a/2]k+O(\ln k)$. The relative variance is consequently exponentially small, uniformly for $n\ge n_0$.

Apply the heavy-edge truncation above with threshold $(1+1/k)m$ at the actual order $n$. Since $b_{\ell,k}=1$, it gives $\mathbb ET_k(G(n,p))\ge(1-o(1))pM/\binom{k}{2}=(1-o(1))M/k^2$. At $P=1/2$ the tangent inequality $d_{1/2}(t)\ge\ln((1-p)/p)(p-t)_+$ gives $D_R\ge\ln((1-p)/p)\mathbb ET_k(G(n,p))$. Including the disjoint range $t>1-p$ gives twice this lower bound for $D_{RB}$. Finally $\ln((1-p)/p)=\ln(2e^{a/k}-1)=(2a+o(1))/k$. Letting $a$ increase to $2\ln(1+\eta)$ proves (5). The estimate requires a fixed positive excess over the displayed baseline, including when applied at an actual Ramsey order.
