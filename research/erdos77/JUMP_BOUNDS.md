# Partial results on diagonal Ramsey growth

## A sharp bound for mixed neighborhoods

In any red/blue coloring of $K_N$, with $N\ge2$ and red edge density $p$, some distinct vertices $x,y$ satisfy
$$
|N_R(x)\cap N_B(y)|\ \ge\ (N-1)p(1-p).
\tag{1}
$$
Wigderson’s Lemma 4.1, attributed there to Kamčev and Müyesser, gives $(N-1)\varepsilon/4$ when each color has density at least $\varepsilon$. Wigderson’s Proposition 1.4 applies that bound to Ramsey numbers under vertex deletion. The following counting argument gives (1). [Wigderson, *Ramsey numbers upon vertex deletion*, §4](https://ywigderson.math.ethz.ch/math/static/VertexDeleted.pdf)

Write $A_{xy}=|N_R(x)\cap N_B(y)|$ and let $d_x$ be the red degree of $x$. Choose $(X,Y)$ uniformly among ordered pairs of distinct vertices. Let $\sigma^2=N^{-1}\sum_x(d_x-(N-1)p)^2$. Counting by the common vertex gives
$$
\mathbb E A_{XY}
 =\frac{\sum_x d_x(N-1-d_x)}{N(N-1)}
 =(N-1)p(1-p)-\frac{\sigma^2}{N-1}.
$$
For $x\ne y$, both $A_{xy}$ and $A_{yx}$ subtract the number of common red neighbors and the indicator of a red $xy$ from their respective red degrees. Consequently $A_{xy}-A_{yx}=d_x-d_y$. Since $|d_x-d_y|\le N-1$ and $\mathbb E(d_X-d_Y)^2=2N\sigma^2/(N-1)$, we obtain
$$
\begin{aligned}
\mathbb E\max(A_{XY},A_{YX})
&=\mathbb E A_{XY}+\tfrac12\mathbb E|d_X-d_Y|\\
&\ge (N-1)p(1-p)-\frac{\sigma^2}{N-1}
       +\frac{N\sigma^2}{(N-1)^2}\\
&\ge (N-1)p(1-p).
\end{aligned}
$$
Some orientation realizes at least the average. In a coloring avoiding a monochromatic $K_k$, each red clique in $N_R(x)\cap N_B(y)$ extends by $x$ and each blue clique extends by $y$. Thus every such neighborhood has at most $R(k-1)-1$ vertices. Taking $N=R(k)-1$ proves the opening inequality.

## Bounding a jump by sampling a maximum clique

Write \(M_k=R(k,k)-1\). For all sufficiently large \(k\), \(M_k/M_{k-1}<23.5\). The same estimate then holds for \(R(k,k)/R(k-1,k-1)\). The proof also controls an interval. For an arbitrary finite red-blue coloring \(G\) let \(n_i(G)\) be the largest order of an induced subgraph with no monochromatic \(K_i\). Suppose \(m\to\infty\), allowing \(G\) to depend on \(m\), and \(\limsup n_m(G)^{1/m}\le17/12\). Then each entry below bounds the upper limit of the largest root \(n_i(G)^{1/i}\) on the indicated interval.

| Range of \(i/m\) | Strict upper bound |
|---|---:|
| \([1,1.10]\) | \(1.77\) |
| \([1,1.18]\) | \(2\) |
| \([1,1.20]\) | \(2.055\) |

Taking a true extremizer at the maximizing output index gives the same bounds for the diagonal Ramsey numbers given the same input bound on \(M_m^{1/m}\). Conversely, a sequence of colorings avoiding a monochromatic \(K_{\lfloor1.18m\rfloor}\) and having at least \(2^{\lfloor1.18m\rfloor}\) vertices has \(\liminf n_m(G)^{1/m}>17/12\). Indeed a subsequence with lower limit at most \(17/12\) would contradict the strict middle entry.

**The finite coloring argument.** Work in an induced set on \(N=n_k(G)\) vertices attaining this maximum. Put \(M=n_{k-1}(G)\). Every mixed neighborhood has size at most \(M\). Fix \(0<q<z<1\) and suppose \(M/(N-1)\le q(1-q)\). By (1) the majority color, named red, has density at least \(1-q\). Take a red neighborhood \(X\) of order \(x\ge(1-q)(N-1)\). Every vertex has at most \(M\le qx\) blue neighbors in \(X\).

Suppose \(\ln N/k\) is bounded away from zero. Take a maximum red clique \(K\) in \(X\), with \(L=|K|\le k-1\). Then \(L/k\) is bounded away from zero, since \(x<R(L+1,k)\) and the binomial bound would otherwise give a subsequence with \(\ln x=o(k)\). The mean number of blue neighbors in \(K\) of a vertex of \(X\setminus K\) is at most \(Lqx/(x-L)=(q+o(1))L\). For any fixed \(0<\delta<z-q\), a positive fraction have at most \((q+\delta)L\) such neighbors. Take \(S\) uniformly of size \(\lfloor zL\rfloor\) in \(K\), and retain the outside vertices all of whose blue neighbors in \(K\) lie in \(S\). For each of the indicated vertices with \(a\) such neighbors the retention probability is \(\binom{\lfloor zL\rfloor}{a}/\binom La\). This decreases with \(a\). A red clique of size \(|S|+1\) among retained vertices would enlarge \(K\) using \(K\setminus S\). Their number is therefore less than \(R(k,|S|+1)\).

Use natural entropy \(h(q)=-q\ln q-(1-q)\ln(1-q)\), and let \(f(z)=(1+z)\ln(1+z)-z\ln z+ze^{-z}P(z)\) be the uniform off-diagonal upper exponent of Lu and Wang. Bound \(R(k,|S|+1)\) by \(R(k,\lfloor zk\rfloor+1)\). Stirling's estimate in the expectation above, \(L\le k\), and then \(\delta\downarrow0\) yield the following implication along any such sequence with \(M/(N-1)\le q(1-q)\):
\[
 \limsup k^{-1}\ln N\le h(q)-z h(q/z)+f(z)=:B(q,z).
\]
The entropy cost is nonnegative, justifying the substitution of \(k\) for \(L\). The estimate is uniform in the host by the same subsequence argument. [Lu and Wang, Section 2, equations (3) and (4)](https://arxiv.org/html/2609.14525v1#S2)

**The consecutive bound.** Take \(q=44537/10^6\) and \(z=47/1000\). Then \(q(1-q)>2/47\), and the four Bernstein coefficients of the cell containing \(z\) give \(P(z)<-2/5\). Combining the entropy terms shows that \(B(q,z)\) is at most
\[
 (q-1)\ln(1-q)+(z-q)\ln(z-q)-2z\ln z
 +(1+z)\ln(1+z)+z(1-z)P_{\max},
\]
where \(P_{\max}<0\) is the largest of the four coefficients. The expression is below \(0.34633<(\ln2)/2\). The classical diagonal lower bound gives \(\liminf k^{-1}\ln M_k\ge(\ln2)/2\), so eventually \(M_{k-1}/(M_k-1)>q(1-q)>2/47\). The strict margin absorbs the additive one and proves the claimed bound. For arbitrary hosts the same argument gives the consecutive bound uniformly whenever \(\ln n_k(G)/k\ge(\ln2)/2\) and \(k\) is sufficiently large. [Pinned coefficients](https://github.com/sichen-wang/diagonal-ramsey-numbers/blob/5ec98f470c43be747ea638f796d1494f9b4c0177/data/source.json) · [Exact arithmetic check](verify_ramsey_jumps.py)

**Crossing several levels.** Put \(A_i=\ln n_i(G)/i\) for nonempty hosts. At \(z=q/(1-q)\) the classical entropy terms in \(B(q,z)\) reduce to \(2h(q)\). For each \(q=0.044,0.046,\ldots,0.150\), fix a rational level \(a\) strictly above
\[
 2h(q)+z(1-z)P_{\max}.
\]
On every step ending at \(A_i\ge a\), the local argument gives \(\ln(n_i(G)/n_{i-1}(G))\le b+o(1)\) with \(b=-\ln(q(1-q))\). Indeed an infinite violating subsequence with \(n_{i-1}(G)/(n_i(G)-1)\le q(1-q)\) would have upper rate at most \(B(q,z)<a\). Above the initial level \(\ln(17/12)\), the preceding consecutive bound also supplies \(b=\ln(23.5)\). All these bounds hold uniformly as \(i\to\infty\).

Suppose the rate crosses from \(a\) to \(a'>a\), staying above \(a\), on indices from \(l\) to \(r\), and \(b>a'\). Summing the logarithmic jumps gives
\[
 r/l\ \ge\ (b-a)/(b-a')-o(1).
\]
For precision, take the first hitting index of \(a'\) after the last index below \(a\) before the final target. Overshoots of either level are \(O(1/l)\) by the consecutive bound at the arriving index. If the initial index already has rate \(a+o(1)\), it can serve as \(l\). The crossing segments for successive levels can be taken disjoint by using the last upcrossing of each level before the final target. Their index ratios multiply to at most the total index ratio.

The certificate uses rational upper levels rounded outward, a lower terminal logarithm, and rounds every product down. From \(17/12\) it obtains crossing factors greater than \(1.100245\), \(1.180143\), and \(1.201368\) for the three target roots. Each has strict slack, so the same comparison works for a slightly smaller target root by continuity. This gives the strict upper limits in the table. For instance, if two subsequences of roots tending to \(\sqrt2\) enclose intermediate indices where the roots tend to at least \(2\), the ratio of the ending to starting indices has lower limit at least \(2.36\). The rise requires a factor greater than \(1.18\), and monotonicity of \(M_i\) requires a further factor of at least \(\ln(2)/\ln(\sqrt2)=2\) for the return. Such spacing still allows oscillation on unbounded scales.

To replay the arithmetic, pass a local copy of the pinned coefficients to `verify_ramsey_jumps.py`, or run `python3 verify_ramsey_jumps.py --fetch` in this directory. The logarithm enclosures use binary range reduction and a rational series with a tail bound.

### An explicit bound for every index

For every \(k\ge2\),
\[
 R(k,k)<\tfrac{123}{5}\,R(k-1,k-1).
\]
Only the finite Erdős–Szekeres and Gupta–Ndiaye–Norin–Wei bounds are needed. Write \(R(r)=R(r,r)\), \(C=123/5\), \(q=17/400\), \(d=(\ln2)/2\). The case \(k=2\) is direct. Otherwise let \(r=k-1\ge2\) and suppose \(R(k)\ge C R(r)\). With \(N=R(k)-1\), \(M=R(r)-1\), this gives \(M/(N-1)\le1/C<q(1-q)\). Take \(X,K,x,L\) from the finite coloring argument, and write \(u=x-L\). The elementary first-moment bound is \(R(r)>(r/6)2^{r/2}\). Indeed on the floor of this many vertices the expected number of monochromatic \(r\)-sets is at most \(2(e\sqrt2/6)^r<1\). Since \(x\ge(1-q)(C R(r)-2)\), \(L\le r\) and \(r+2\le r2^{r/2}\),
\[
 u>\tfrac52\,r\,2^{r/2}.
\]

Choose \(S\) by retaining each vertex of \(K\) independently with probability \(\tau=qy/[(1-q)(1-y)]\), using either \(y=q\) or \(y=1/20\). For each vertex of \(X\setminus K\) let \(a_v\) count its blue neighbors in \(K\). Then \(\sum_v a_v/u\le qL(1+L/u)\). The expected number retained outside \(K\) is \(\sum_v\tau^{a_v}\ge u\tau^{qL(1+L/u)}\) by Jensen, and is less than \(\mathbb E R(k,|S|+1)\) by maximality of \(K\). Also \(\mathbb E y^{-|S|}=(1-\tau+\tau/y)^L\), and
\[
 \ln(1-\tau+\tau/y)-q\ln\tau
   =h(q)+q\ln((1-y)/y).
\]
For both choices of \(y\), \(q\ln(1/\tau)<3/10\). The extra term \(qL^2\ln(1/\tau)/u\) is less than \(1/4\), using \(r/2^{r/2}\le2\).

For \(2\le r\le1500\), Erdős–Szekeres gives \(R(k,j+1)\le(1-q)^{-r}q^{-j}\). Taking \(y=q\) and \(L\le r\) gives \(\ln u\le 2rh(q)+1/4\). But
\[
 r(2h(q)-d)+1/4<\ln(5r/2)
\]
at \(r=2,1500\) by rational logarithm bounds, and throughout the interval by concavity of the right side minus the left side. This contradicts the lower bound on \(u\).

For \(r\ge1500\) take \(y=1/20\). The finite off-diagonal theorem gives \(R(k,j+1)\le4(k+j+1)(1-\phi y)^{-k/2}y^{-(j+1)}\), with \(\phi=(1+\sqrt5)/2\). Since \(K\subseteq X\) extends in red by its anchor, \(L\le k-2\), so \(4(k+j+1)\le8k\) for \(j\le L\). Writing \(F=h(q)-\tfrac12\ln(1-\phi y)+q\ln((1-y)/y)\), the expectation bound gives \(\ln u\le kF+\ln(160k)+1/4\). Comparison with the lower bound on \(u\) gives \(k(d-F)<\ln(64k/r)+d+1/4\). The left side exceeds \(5\) at \(k=1501\) and increases. The right side is less than \(5\) at \(r=1500\) and decreases. These certified endpoint inequalities use \(\phi<1.619\). This finishes all indices. [Gupta et al., Observation 3 and Theorem 5](https://arxiv.org/html/2407.19026v2#S2) · [Rational endpoint checks](verify_ramsey_jumps.py)

