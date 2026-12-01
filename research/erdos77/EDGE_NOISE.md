# Edge noise as a test for the diagonal Ramsey root

Let $M_k=R(k,k)-1$. For $2\le n\le M_k$ let $S_k(n)$ be the nonempty set of labeled red–blue colorings of $K_n$ without a monochromatic $K_k$, put $M=\binom n2$, and write $q=|S_k(n)|/2^M$. We always draw the original coloring uniformly from $S_k(n)$. The boundary probability $\delta_k(n)$ is the chance that flipping a single uniformly chosen edge makes the coloring invalid.

The following are equivalent.

1. $R(k,k)^{1/k}\to\sqrt2$.
2. For every sufficiently large $k$ one can choose $n=n_k\le M_k$ with $\ln(M_k/n_k)=o(k)$ and $\delta_k(n_k)=o(1/k)$.
3. For some fixed $\lambda>0$, at orders $n_k$ as in item 2, independently resampling each edge with probability $\lambda k/M$ and giving it a fresh fair color leaves a valid coloring with probability $1-o(1)$.

Here resampling touches $\lambda k$ edges in expectation. For item 3, equivalence holds for each fixed $\lambda>0$. The criteria allow both the exact maximum and orders exponentially close to it. On any sequence of **actual** extremal orders $n=M_k$ with $\liminf (\ln n)/k>\ln\sqrt2$, the one-edge boundary is $\Omega(1/k)$ and the survival probability in item 3 is bounded away from one. The converse uses the near-maximum orders constructed below. [Counting input above the classical scale](AVOIDANCE_ENTROPY.md)

## One edge and rare independent noise

Put $D=-\ln q$. For any nonempty subset $S$ of the $M$-dimensional binary cube with fraction $q$, the edge-isoperimetric inequality gives
$$
D\le M(\ln 2)\delta,\qquad
\delta=\Pr_{x\text{ uniform in }S,\,i\text{ uniform}}(x\oplus e_i\notin S).
\tag{1}
$$
In fact the mean internal degree is $M(1-\delta)\le\log_2|S|$. One elementary proof splits $S$ on the last coordinate. If the two sections have sizes $a,b$, the number of edges between them is at most $\min(a,b)$. Induction with $0\log_2 0=0$ then bounds twice the number of internal edges by $a\log_2a+b\log_2b+2\min(a,b)\le(a+b)\log_2(a+b)$. The final inequality is the binary entropy bound $H_2(t)\ge2\min(t,1-t)$, from concavity on each half of $[0,1]$. [Harper, *Optimal numberings and isoperimetric problems on graphs*](https://doi.org/10.1016/S0021-9800(66)80059-5)

Let $P(p)$ be the chance of remaining in $S$ after flipping each bit independently with probability $p\in(0,1/2]$. The finite bounds are
$$
1-pM\delta\le P(p)\le q^{p/(1-p)}.
\tag{2}
$$
For the lower bound, start from the fair law on the whole cube and visit the coordinates in a fixed order, independently flipping at the specified rate. The current state has the fair law at every step, and the next flip coin is independent of it. The probability of leaving $S$ at step $i$ is $pq$ times the fraction of $S$ whose neighbor at coordinate $i$ is outside $S$. Sum these over the coordinates and divide by $q$ to bound the chance of any exit when starting inside $S$. This bounds the failure probability even if a path could later reenter $S$.

For the upper bound let $T_\rho$ be the fair-cube noise operator with correlation $\rho$ and take $f=\mathbf 1_S$. With $\rho=1-2p$, its self-adjointness and semigroup property, followed by cube hypercontractivity, give
$$
qP(p)=\langle f,T_\rho f\rangle
=\|T_{\sqrt\rho}f\|_2^2
\le \|f\|_{1+\rho}^2=q^{2/(1+\rho)}.
$$
Division by $q$ gives (2). Resampling a bit at rate $\lambda k/M$ has the same law as flipping it at rate $p=\lambda k/(2M)$. [Bonami, *Étude des coefficients de Fourier des fonctions de $L^p(G)$*](https://aif.centre-mersenne.org/articles/10.5802/aif.357/)

## Exactly r flips

Write $J_r$ for the success probability after flipping exactly $r$ uniformly chosen coordinates. For $1\le r\le M/2$,
$$
1-r\delta\le J_r
\le C\sqrt r\,q^{r/(M-r)}
\tag{3}
$$
for an absolute $C$. For the lower bound, expose the $r$ distinct coordinates in a uniform random order. Conditional on any such list, each intermediate state started from the fair cube law is again fair. The unconditional sum of the exit probabilities is $rq\delta$, since the coordinate at each step is uniform. Condition on starting in $S$ as in (2).

For the upper bound take $p=r/M$ in (2). The independent-flip operation, conditional on exactly $r$ flips, is uniform among sets of $r$ coordinates. Its mix over the number of flips has nonnegative terms, so $P(p)\ge\Pr(\operatorname{Bin}(M,p)=r)J_r$. Stirling's bounds give $\Pr(\operatorname{Bin}(M,r/M)=r)\ge c/\sqrt r$ for an absolute $c>0$ and $1\le r\le M/2$. This yields (3).

In particular, on a high-rate sequence of actual extremal orders, (3) gives $J_r\le C\sqrt r\exp(-c_0r/k)$ for some $c_0>0$. There is a corresponding equivalent criterion. At orders $n_k$ as in item 2, take integers $1\le r_k\le\binom{n_k}{2}/2$ with $r_k/(k\ln(r_k+1))\to\infty$, for instance $r_k=k^2$. Then $J_{r_k}\ge\exp(-o(r_k/k))$ is sufficient for the root to tend to $\sqrt2$, and such orders and radii exist if the root tends to $\sqrt2$. The factor $\sqrt r$ in (3) is why this upper-bound argument uses larger radii than the independent-noise test.

## Why the tests are equivalent

On any subsequence with $\ln n_k\ge(\ln\sqrt2+\varepsilon)k$ for fixed $\varepsilon>0$, the avoidance-entropy estimate gives $D\ge c_\varepsilon M/k$ for some positive constant. Inequality (1) gives $\delta\ge c_\varepsilon/(k\ln2)$. At $p=\lambda k/(2M)$, inequality (2) gives $P(p)\le\exp(-c_\varepsilon\lambda/2)$, and (3) gives the stated exact-radius estimate. When $n_k\le M_k$ and $\ln(M_k/n_k)=o(k)$, every fixed positive excess of $(\ln M_k)/k$ over $\ln\sqrt2$ would appear, with a slightly smaller excess, in $(\ln n_k)/k$. Thus each probability condition rules out a high-rate subsequence. The classical lower bound gives the reverse limiting inequality. [Avoidance-entropy estimate](AVOIDANCE_ENTROPY.md)

Conversely, if the diagonal root tends to $\sqrt2$, take $n_k=\lfloor 2^{k/2}\rfloor$. The first moment gives $1-q\le 2^{1+k/2}/k!=o(1/k)$, so these orders are available and satisfy $\ln(M_k/n_k)=o(k)$. Each of the perturbations above preserves the fair law on all labeled colorings. Its failure probability from a uniformly chosen valid coloring is therefore at most $(1-q)/q$. This gives all three probability conclusions, including the exact-radius condition. The same equivalences apply with tests along an increasing sequence $k_i$ satisfying $k_{i+1}/k_i\to1$. The estimates force convergence along that sequence, and monotonicity of $M_k$ fills the gaps. [Spencer, *Ramsey's theorem—A new lower bound*](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/slides/spencerLBR.pdf)

## Clique witnesses and sparse enumeration at exact orders

A flip of edge $xy$ to color $c$ is forbidden exactly when the original coloring contains a $c$-colored $K_k$ minus the edge $xy$, with all the other edges on that vertex set in color $c$. Indeed, a new monochromatic clique must use the flipped edge, and a witness with that edge missing in color $c$ becomes a clique after the flip.

Each witnessed edge in the original opposite color is incident to an endpoint $x$ in a $c$-colored $K_{k-1}$ formed by $x$ and the $k-2$ other vertices of a witness. A fixed $c$-colored $K_{k-1}$ accounts for at most $(k-1)(k-2)$ distinct witnessed edges. For each choice of $x$ in it, the common $c$-neighborhood of the other $k-2$ clique vertices is a clique of the opposite color, since a $c$-edge in that neighborhood would complete a $K_k$. It contains $x$ and has at most $k-1$ vertices, yielding at most $k-2$ possible second endpoints.

Suppose along a sequence of true extremal orders that the log number of isomorphism classes is $o(M/k)$. The log labeled count is then also $o(M/k)$, since each class contributes at most $n!$ labelings and $\ln(n!)=o(M/k)$ for $n=M_k$. The internal-degree form of (1) and Markov's inequality show that a uniform labeled extremizer has $o(M/k)$ individually reversible edges with probability tending to one. Thus almost all its edges have the clique witness above. In particular it has $\Omega(M/k^2)$ top cliques of each color, by counting the witnessed edges in the opposite color and using the Erdős–Szemerédi lower bound on both color densities in exponential-size Ramsey graphs. Also $D=M\ln2-o(M/k)$, so (3) gives $J_r\le C\sqrt r\exp[-(\ln2-o(1))r]$ throughout $1\le r\le M/2$. These are consequences of sparse enumeration, whose validity at true large orders remains unknown. [Erdős and Szemerédi, *On a Ramsey type theorem*](https://combinatorica.hu/~p_erdos/1972-08.pdf) · [Enumeration and extension at exact orders](EXTREMIZER_SYMMETRY.md)


## Exact one-edge boundaries in small catalogues

Call an edge pivotal if its flip invalidates the coloring. The replay checks each edge of each representative in two ways. It searches the original graph for the rooted opposite-color clique witness, and separately flips the edge and checks the entire modified graph for forbidden cliques. The resulting pivotal counts agree edge by edge. For threshold 3 it enumerates all labeled fair signings on four and five vertices. For threshold 4 it uses McKay's complete pinned catalogues and weights each representative by its number of labeled realizations, $n!/|\operatorname{Aut}(G)|$. [Catalogue provenance and automorphism replay](EXTREMAL_CATALOGUE_COUNTS.md) · [Edge-noise replay](verify_edge_noise.py)

| Threshold $k$ | Vertices $n$ | Labeled avoiders | Range of pivotal edges | $\delta_k(n)$ |
|---:|---:|---:|---:|---:|
| 3 | 4 | 18 | 2–4 | $5/9$ |
| 3 | 5 | 12 | 10 | $1$ |
| 4 | 15 | 740252665152000 | 94–105 | $221387/237755$ |
| 4 | 16 | 5230697472000 | 120 | $1$ |
| 4 | 17 | 2615348736000 | 136 | $1$ |

In particular, every single-edge flip is invalid at the true extremal orders $M_3=5$ and $M_4=17$, and also at $n=M_4-1=16$.

Deleting vertices from the unique largest coloring gives a different answer for the same edge-flip experiment. At $k=3,n=4$ its pivotal probability is $2/3$, compared with $5/9$ under the uniform law. At $k=4,n=15$ it is $34/35$, exceeding the uniform result by $1915/47551$, or about 4.03 percentage points. The replay tests every one of the 136 ways to delete two vertices from the largest order-17 coloring. [Exact replay](verify_edge_noise.py)

In fact, in the order-17 coloring, for every pair the common neighbors in the proposed new edge color induce the four-vertex path. A flip in a restriction fails exactly when the retained vertices contain an edge of that path. Conditional on retaining the two endpoints, the other $n-2$ vertices are a uniform subset of the remaining 15. The path has one empty independent set, four singleton sets and three independent pairs. Therefore the pivotal probability after uniform restriction to any $2\le n\le17$ is
$$
1-\frac{\binom{11}{n-2}+4\binom{11}{n-3}+3\binom{11}{n-4}}{\binom{15}{n-2}},
$$
where out-of-range binomial coefficients are zero. The finite data show a difference in the statistic itself. The asymptotic [restriction-support bound](RESTRICTION_SUPPORT.md) concerns total variation and by itself makes no prediction about this particular statistic.
