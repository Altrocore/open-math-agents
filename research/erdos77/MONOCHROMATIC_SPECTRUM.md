# Hereditary bounds from monochromatic clique counts

Write $M_k=R(k,k)-1$. For a red–blue coloring $G$, let $\mathcal H_t(G)$ be the $t$-uniform hypergraph whose edges are its monochromatic $t$-cliques, in either color. Its independent sets induce colorings avoiding a monochromatic $K_t$. Its chromatic number is the minimum number of such sets in a vertex partition. In particular, for every $G$ of order $n$,
$$
\alpha(\mathcal H_t(G))\le M_t,
\qquad
\chi(\mathcal H_t(G))\ge n/M_t.
$$

## A finite comparison from the clique spectrum

In a $K_k$-avoiding coloring on $n$ vertices take $2\le t<k$ and put
$$
U_j=\min\{n,R(k-j,k)-1\},\qquad
D=\frac{2}{(t-1)!}\prod_{j=1}^{t-1} U_j.
$$
A $j$-clique in one color has at most $U_j$ common neighbors in that color. Its common neighborhood avoids a $K_{k-j}$ in its color and a $K_k$ in the other. Counting ordered extensions of a fixed vertex, then dividing by $(t-1)!$, shows that the maximum degree of $\mathcal H_t(G)$ is at most $D$.

Here is a numerical consequence at actual Ramsey order. Take a $K_k$-avoiding $G$ on $M_k$ vertices, and use $n=M_k$ in the definition of $D$. Then
$$
 M_t\ \ge\ (1-1/t)M_k\min\{1,D^{-1/(t-1)}\}.                 \tag{1}
$$
Indeed, retain vertices independently with probability $p$, then delete one vertex from each surviving hyperedge. The expected number left is at least $pn-p^t|E(\mathcal H_t)|\ge pn-p^t nD/t$. Set $p=\min\{1,D^{-1/(t-1)}\}$, using $p=1$ when $D=0$. The same proof can use the actual average degree $t|E(\mathcal H_t)|/n$ in place of $D$.

This bound also controls the chromatic number. In any induced subhypergraph, the same maximum degree bound gives an independent set containing a fraction at least $\rho=(1-1/t)\min\{1,D^{-1/(t-1)}\}$ of the remaining vertices. Removing such sets successively gives
$$
\chi(\mathcal H_t(G))\le 1+\lceil\rho^{-1}\ln n\rceil.
$$
The independence and chromatic bounds therefore give the same exponential comparison when $n$ is exponential in $k$. A degree ceiling alone leaves little room to improve this comparison. For example, take a disjoint union of complete $t$-uniform hypergraphs on blocks of size $b$ with $\binom{b-1}{t-1}\le D$. Every independent set uses at most $t-1$ vertices per block. If $D^{1/(t-1)}$ is exponential in $k$, we can take $b$ exponential at that rate, up to factors polynomial in $t$. The example concerns abstract hypergraphs. It does not assert that the clique hypergraphs of avoiding colorings can attain this bound.

For $t=\lfloor\lambda k\rfloor$ with $0<\lambda<1$, suppose $k^{-1}\ln M_k\to a$ along some indices and an upper profile $f$ satisfies $\ln(R(\lfloor xk\rfloor,k)-1)\le kf(x)+o(k)$ uniformly on the relevant aspect interval. Whenever $f$ is continuous there, (1) gives
$$
 \liminf\frac{\ln M_{\lfloor\lambda k\rfloor}}{k}
 \ \ge\ \frac1\lambda\int_0^\lambda (a-f(1-x))_+\,dx.      \tag{2}
$$
The factorial and the prefactor in (1) contribute $o(k)$ after taking logarithms. This comparison uses the distribution of the available extensions across all prefix lengths of a clique.

## Why this count does not exclude the slowly oscillating table

The ordered-prefix degree bound and (1) are compatible, at every fixed proportional reduction asymptotically, with the table whose diagonal roots oscillate between $\sqrt2$ and $8/3$. The table has a component obtained from
$$
B(r,s)=\binom{r+s}{r},\qquad
D_0(r,s)=\max_{u\le r,\ v\le s} B(u,v)3^{-\min(u,v)},\qquad
F(r,s)=\ln\frac{B(r,s)}{D_0(r,s)} .
$$
The component is $\exp(g(F(r,s))-O(1))$. Here $g(x)=\int_0^x h(y)\,dy$, with the slowly varying phase function $h$ from the table. The diagonal logarithmic rate at $k$ is $h_k\ln(8/3)+o(1)$ for a phase factor $h_k$ bounded away from zero. The diagonal at $\lfloor\lambda k\rfloor$ has the same phase factor up to $o(1)$ for each fixed $\lambda>0$. [Construction of the table](BROAD_COMPARISON_TABLE.md)

For $r\le s$ one has $D_0(r,s)=\max_{u\le r}B(u,s)3^{-u}$. Indeed, if the short coordinate in a candidate $(u,v)$ is $u$, increase $v$ to $s$. If it is $v$, replace the candidate by $(v,s)$. In either case the candidate does not decrease. At $s=k$ and $r=\lfloor\sigma k\rfloor$, Stirling's formula yields
$$
 k^{-1}F(r,s)=F_*(\sigma)+o(1),\qquad
 F_*(\sigma)=
 \begin{cases}
 \sigma\ln3,&0\le\sigma\le1/2,\\
 (1+\sigma)\ln(1+\sigma)-\sigma\ln\sigma-\ln(3/2),&1/2\le\sigma\le1.
 \end{cases}
$$
The maximizer of the damped binomial exponent is at $\min(\sigma,1/2)$. The function $F_*$ is increasing and $\ln3$-Lipschitz, with $F_*(1)=\ln(8/3)$. At fixed $\lambda<1$, slow variation gives $k^{-1}g(F(r,k))=h_k F_*(\sigma)+o(1)$ uniformly for $\sigma\in[1-\lambda,1]$.

Substitute the comparison entries for the orders used in $U_j$. The oscillatory component is a lower bound on each mixed entry, including when another component wins. Consequently the logarithmic loss $k^{-1}(\ln n-\ln U_j)$ is **at most** $h_k(\ln3)j/k+o(1)$, uniformly for $j<t$. The exponent supplied by the right side of (1), divided by $k$, is therefore at most $h_k(\ln3)\lambda/2+o(1)$. The table's earlier diagonal exponent is instead $h_k\lambda\ln(8/3)+o(1)$, strictly larger. This comparison has slack at every fixed $0<\lambda<1$.

A stronger hypergraph argument would need more than the degree bound obtained by counting ordered clique extensions. For example, the structure of intersections between cliques, or of the available transversals in restricted colorings, is absent from (1).

## A separate finite comparison excludes that table

There is a direct way to rule out the displayed numerical table as a table of actual two-color orders. It uses blue joins of smaller colorings. Write $N(r,s)=R(r+1,s+1)-1$ for clique-cap parameters. If $G_1,G_2$ attain $N(r,s_1)$ and $N(r,s_2)$ respectively, color every edge between them blue. A red clique stays inside one part, and a blue clique has at most $s_i$ vertices in part $i$. Thus the actual orders obey
$$
 N(r,s_1+s_2)\ge N(r,s_1)+N(r,s_2).                              \tag{3}
$$

The oscillating table $X$ violates (3) at arbitrarily large $r$, with $(s_1,s_2)=(2r,r)$. For $s\ge2r$ the ratio of consecutive terms $B(u,s)3^{-u}$ as $u$ increases to $r$ is $(s+u)/(3u)\ge1$. Hence $D_0(r,s)=B(r,s)3^{-r}$ and $F(r,s)=r\ln3$ **exactly** throughout this range. The rounded oscillatory component $Y$ is accordingly independent of $s$ there.

There are arbitrarily large $r$ along which $g(r\ln3)/r\to\ln3$, by the slow phase variation and its upper limit of one. Along such indices $Y$ beats every other component at both $(r,2r)$ and $(r,3r)$. The original-strip components and the grid are polynomial. The damped genuine-table component is at most $1+(4/3)^{3r+1}$, from the binomial estimate summed over the possible shorter caps. The biased random lower component is at most $1+2^{3r/2}$, because one of $p,1-p$ is at least $1/2$. The ordered-word lower component is at most $1+O(r)2^r$. All these bounds have exponential rates strictly below $\ln3$. Therefore
$$
 X(r,3r)=X(r,2r)<X(r,2r)+X(r,r).
$$
The missing increment $X(r,r)$ is exponential in $r$. This excludes the particular slowly oscillating table through a finite join comparison, even though (1) does not distinguish it. It leaves open whether other slowly oscillating tables can obey both the hereditary bounds and the join comparisons. [Components of the comparison table](BROAD_COMPARISON_TABLE.md#keeping-the-actual-boundary-and-lower-bounds)
