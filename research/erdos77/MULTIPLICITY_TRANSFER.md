# From Ramsey multiplicity to an upper bound on diagonal growth

Let \(c_m\) be the limiting minimum proportion of monochromatic \(m\)-sets in red–blue colorings as the host order tends to infinity. If
\[
  -\log_2 c_m=(1/2+o(1))m^2,
\]
then \(\limsup_{k\to\infty} R(k,k)^{1/k}<2.735\). Using only the classical binomial Ramsey upper bound in place of Lu and Wang's off-diagonal profile gives \(2.79\). The hypothesis concerns the leading quadratic exponent. It allows a factor exponentially small in \(m\) relative to the random coloring. Whether this exponent equals \(1/2\) is open. The bounds here are conditional and allow distinct upper and lower limits. [Multiplicity constants and the large-clique question, §5.1](https://doi.org/10.1007/s10208-024-09675-6) · [Lu and Wang, equations (3)–(4)](https://arxiv.org/html/2609.14525v1#S2)

## A bound on the whole off-diagonal profile

Use base-two logarithms throughout, and put
\[
 D=\limsup_{m\to\infty}m^{-2}\log(1/c_m),\qquad
 F(x,y)=\limsup_{u\to\infty}\frac{\log R(\lfloor ux\rfloor,\lfloor uy\rfloor)}{u}
 \quad(x,y>0).
\]
The scaling variable \(u\) is real. Thus \(F\) is positively homogeneous, symmetric and nondecreasing in each coordinate. Set \(F(x,0)=F(0,x)=0\). The random coloring gives \(D\ge1/2\). Counting a monochromatic \(m\)-set in every \(R(m,m)\)-set gives \(c_m\ge\binom{R(m,m)}m^{-1}\), so \(D\) is finite.

For every \(0<s\le t\),
\[
 F(s,t)^2\le 4D\int_0^t F(s,y)\,dy. \tag{1}
\]
In particular, with \(C=2\sqrt{D\int_0^1 F(1,y)\,dy}\),
\[
 F(s,t)\le 2Dt+(C-2D)s,\qquad F(1,1)\le C. \tag{2}
\]

**Counting homogeneous subsets.** Write \(K(G)\) for the total number of nonempty monochromatic vertex subsets of a coloring on \(N\) vertices, counting each singleton once. For any \(m\), replace each vertex by an equal class, with the original colors between classes. Sample \(m\) block indices independently. A monochromatic sample must have a homogeneous set of occupied indices. Each possible set of at most \(m\) indices accounts for at most \(m^m\) ordered samples. Consequently \(c_m\le K(G)m^m/N^m\). Formally, one may sample distinct vertices of the enlarged host, then send the common class size to infinity with \(m,N\) fixed. Taking \(m=\lfloor\log N/(2D)\rfloor\) gives, uniformly over all such colorings,
\[
 \log K(G)\ge (1/(4D)-o(1))(\log N)^2.
\]
Feige, Kenyon and Kogan proved the unconditional coefficient \(1/4\) for the total count, and their random example has coefficient \(1/2\). Under the displayed hypothesis the lower bound above matches \(1/2\). [Feige, Kenyon and Kogan, Theorems 1.1–1.2](https://arxiv.org/abs/1703.09682)

Now let \(G\) have \(R(a,b)-1\) vertices and avoid a red \(K_a\) and a blue \(K_b\). For every ordered red \(j\)-clique, its common red neighborhood has fewer than \(R(a-j,b)\) vertices. The number of red cliques of any one permissible size is at most \(\prod_{i=1}^a R(i,b)\), by counting successive extensions and bounding the omitted factors below by one. The blue count uses \(\prod_{i=1}^b R(a,i)\). Thus
\[
 K(G)\le (a+b)\max\left\{\prod_{i=1}^a R(i,b),\ \prod_{i=1}^b R(a,i)\right\}.
\]
This extension count is also used in Székely's bound on the total number of homogeneous sets. [Feige, Kenyon and Kogan, §4.1](https://arxiv.org/abs/1703.09682)

Take \(a=\lfloor us\rfloor,\ b=\lfloor ut\rfloor\) and pass to the upper limit after division of the logarithms by \(u^2\). The two sums are bounded by the respective integrals \(\int_0^s F(x,t)\,dx\) and \(\int_0^t F(s,y)\,dy\). To see this, use the step functions \(u^{-1}\log R(\max(1,\lfloor ux\rfloor),b)\) and their blue counterparts. Their integrals differ from the normalized sums by \(O(1/u)\). The binomial Ramsey bound dominates them by a common constant, so reverse Fatou applies along any sequence of scales. The exponentially growing \(R(a,b)\) and \(R(a,b)-1\) give the same logarithmic rate. For \(s\le t\), homogeneity and monotonicity give \(sF(vs,t)=tF(vs^2/t,s)\le tF(vt,s)\) for \(0\le v\le1\). After integration, the second integral is the larger. This proves (1).

For fixed \(s>0\) let \(Z(t)=2\sqrt{D\int_0^t F(s,y)\,dy}\). It is positive and absolutely continuous on compact intervals bounded away from zero, by the ordinary exponential diagonal lower bound and monotonicity. For \(t\ge s\), (1) gives \(Z'(t)=2D F(s,t)/Z(t)\le2D\) almost everywhere. Since \(Z(s)=sC\), integration proves (2).

## The numerical comparisons

Under the leading-exponent hypothesis \(D=1/2\). Let \(g\) be any available upper bound for \(F(1,x)\) on \([0,1]\). For every \(0<T<1\), (2) and the definition of \(C\) give
\[
 C^2\le 2\int_0^T g(x)\,dx+2(1-T)+(C-1)(1-T^2). \tag{3}
\]

For the binomial bound use \(g(x)=(1+x)\log_2(1+x)-x\log_2 x\) and \(T=39/100\). The integral is at most \(2194848771/7812500000\). Substituting \(C=1.48\) makes the left side of (3) strictly larger than the right, and their difference increases thereafter. Thus \(F(1,1)<1.48\) and \(2^{F(1,1)}<2.79\).

For Lu and Wang's profile use \(T=463/1000\). The upper bound for the integral of \(g\) is \(21182843079/62500000000\). Equation (3) now excludes every \(C\ge 1.4515\), which gives the bound \(2.735\). These comparisons use exact rational enclosures of logarithms and of the integral over the published piecewise cubic. The deduction (1)–(3) is a written proof. [Exact checker](verify_multiplicity_transfer.py) · [Source coefficients at the recorded revision](https://github.com/sichen-wang/diagonal-ramsey-numbers/blob/5ec98f470c43be747ea638f796d1494f9b4c0177/data/source.json)

~~~sh
python3 verify_multiplicity_transfer.py
python3 verify_multiplicity_transfer.py /path/to/data/source.json
~~~

## A consequence at comparable clique sizes

Either the upper diagonal Ramsey limit is strictly below \(3\), or there are infinitely many \(m\) with \(c_m<2^{-9m^2/16}\). More locally, there are constants \(K,k_0\) such that every \(k\ge k_0\) with \(R(k,k)\ge 3^k\) has such a witness \(m\in[k/K,Kk]\).

Indeed, writing \(J=\int_0^T g(x)\,dx\), the counterpart of (3) for general \(D\) is
\[
 C^2\le 4D\left[J+\tfrac12 C(1-T^2)+D(1-T)^2\right].
\]
Use \(T=586/1000\) and the Lu–Wang bound \(J\le 499335207939/10^{12}\). For \(D=9/16\) the right side is strictly below the left at \(C=1.5849\), and the difference in favor of the left increases for larger \(C\). The right side increases in \(D\). Since \(1.5849<\log_2 3\), this proves the global alternative. The same exact checker verifies the strict comparisons.

For the local assertion, suppose there were arbitrarily wide multiplicative windows around counterexamples. Choose increasing \(k_j\ge j\) with \(R(k_j,k_j)\ge3^{k_j}\) and \(c_m\ge 2^{-d m^2}\) for every integer \(k_j/j\le m\le jk_j\), where \(d=9/16\). Replace \(F\) in the proof by
\[
 F_*(x,y)=\sup_{\lambda>0}\limsup_{j\to\infty}
 \frac{\log R(\lfloor\lambda k_j x\rfloor,\lfloor\lambda k_j y\rfloor)}
      {\lambda k_j}.
\]
It is again homogeneous, symmetric and coordinatewise nondecreasing, and \(F_*(1,1)\ge\log_2 3\). For fixed \(\lambda,x,y>0\), the critical host of order \(N=R(\lfloor\lambda k_jx\rfloor,\lfloor\lambda k_jy\rfloor)-1\) has \(\log N\) bounded above and below by positive constants times \(k_j\). This follows from the binomial upper bound and the diagonal lower bound. Hence \(m=\lfloor\log N/(2d)\rfloor\) belongs to the prescribed window for all large \(j\). The counting proof gives \(\log K(G)\ge(\log N)^2/(4d)-O(k_j\log k_j)\) on this sequence. The two integral upper bounds in (1) work with \(F_*\), since it dominates each pointwise upper limit along \(\lambda k_j\). They are independent of \(\lambda\), so taking the supremum over \(\lambda\) proves (1) for \(F_*,d\). The preceding numerical contradiction applies. This proves existence of a finite window factor \(K\).
## Sampling only powers of two

Write \(b_m=\log_2(1/c_m)/m^2\). If
\[
 \limsup_{j\to\infty} b_{2^j}\le 0.5001,
 \qquad\text{then}\qquad
 \limsup_{k\to\infty} R(k,k)^{1/k}<3.
\]
The density assumption on powers of two is open. This implication follows from a loss estimate for sampling clique sizes at geometric intervals.

In detail, suppose \(m_j\) increases to infinity, \(\limsup m_{j+1}/m_j\le B\) and \(\limsup b_{m_j}\le d\), where \(B\ge1\) and \(d>0\). Then (1) and (2) hold with \(D\) replaced by
\[
 d_{\rm eff}=d(B+1)^2/(4B).
\]
To see this, put \(z=\log_2 N\) and \(x=z/(2d)\). Choose the nearer of the two sampled sizes \(u,v\) bracketing \(x\). Its relative distance from \(x\) is at most \((v-u)/(v+u)\), since the largest relative error on \([u,v]\) occurs at the arithmetic midpoint. Thus the chosen \(m\) has \(|m/x-1|\le (B-1)/(B+1)+o(1)\). The bound \(K(G)\ge c_m N^m/m^m\) gives
\[
 \log_2 K(G)\ge mz-dm^2-o(z^2)
 =d x^2-d(m-x)^2-o(z^2)
 \ge z^2/(4d_{\rm eff})-o(z^2).
\]
This uniform lower bound for homogeneous sets is the only use of the multiplicity hypothesis in the derivation of (1). For dyadic samples and \(d=5001/10000\) it gives \(d_{\rm eff}=45009/80000\). At \(T=0.586\) and \(C=1.5849\) the quadratic comparison still has a strict margin greater than \(0.0002\), using the same rational upper bound for \(J\) as above. The arithmetic checker verifies the exclusion at this new exponent. The factor \(8/9\) retained by the dyadic sampling is stated independently in Lean. [Dyadic inequality](MultiplicityDyadic.lean) · [Arithmetic checker](verify_multiplicity_transfer.py)

There is also a local consequence. There exist \(K,k_0\) such that whenever \(k\ge k_0\) and \(R(k,k)\ge3^k\), some integer interval \([n,2n]\subset[k/K,Kk]\) satisfies \(b_m>0.5001\) for **every integer** \(m\) in it. Indeed, failure would give a sequence \(k_j\) as in the preceding local argument, on whose widening windows every contained interval \([n,2n]\) contains an index with \(b_m\le0.5001\). For \(x\) proportional to \(k_j\), such good indices bracket \(x\) inside the window. Consecutive bracketing indices \(u<v\) obey \(v\le2u+2\), by applying the assumption to \([u+1,2u+2]\) in the interior. The relative error is at most \(1/3+o(1)\). This gives the same lower bound for \(\log_2 K(G)\) along every fixed rescaling of \(k_j\). Applying the preceding argument with \(F_*\) gives \(F_*(1,1)<1.5849\), contradicting \(F_*(1,1)\ge\log_2 3\).
