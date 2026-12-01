# A large diagonal Ramsey jump forces a quadratic loss in the number of colorings

Let $M_k=R(k,k)-1$. Write $A_k(n)$ for the number of red-blue colorings of the pairs of $[n]$ avoiding a monochromatic $K_k$, and let
$$
D_k(n)=\binom n2-\log_2 A_k(n).
$$
Thus $2^{-D_k(n)}$ is the probability that a fair random coloring avoids $K_k$ in both colors. Take $D_k(n)=+\infty$ when $A_k(n)=0$. For $k\ge3$, $n\ge1$ and $m=M_{k-1}$,
$$
D_k(n)\ \ge\ \sum_{j=2m+1}^{n-1}
  -\log_2\!\left(2^{-j}\sum_{i=0}^m\binom ji\right)
\ \ge\ \frac{(n-1-2m)_+^3}{6n\ln2}.                                  \tag{1}
$$
Here $u_+=\max(u,0)$ and an empty sum is zero. In particular, if $M_k/M_{k-1}\ge2+\epsilon$ along a subsequence, then $D_k(M_k)\ge c_\epsilon M_k^2$ there for all sufficiently large $k$. Conversely, $D_k(M_k)=o(M_k^2)$ along any subsequence forces $M_k/M_{k-1}\le2+o(1)$ along it.

## Comparing two ways to add one vertex

Fix a $k$-avoiding host on $j$ vertices. A binary string $x$ specifies the colors of the edges from one proposed new vertex to that host. Call the star admissible when the extension still avoids both monochromatic $K_k$'s. For admissible $x,y$, the set where $x$ is red and $y$ is blue avoids a red $K_{k-1}$ by admissibility of $x$ and a blue $K_{k-1}$ by admissibility of $y$. It has at most $m$ vertices. The other direction of disagreement has the same bound. Thus the family of admissible stars has Hamming diameter at most $2m$.

Kleitman's diameter theorem says that a family in the binary $j$-cube of diameter at most $2m<j$ has at most $\sum_{i=0}^m\binom ji$ elements. Consequently each labeled host has at most this many admissible extensions when $j>2m$ and at most $2^j$ otherwise. Counting extensions for each $j=0,\ldots,n-1$ proves the first inequality of (1). This uses all actual top-clique constraints of the host. A proposed star must avoid extending every red and every blue $K_{k-1}$. In formulas with some of those constraints removed, the disagreement sets can contain the omitted cliques. [Kleitman, *On a combinatorial conjecture of Erdős*](https://doi.org/10.1016/S0021-9800(66)80027-3)

There is a version allowing deletions. For an arbitrary signing $x$, let $d(x)$ be the least number of host vertices meeting all red $K_{k-1}$'s signed entirely red and all blue $K_{k-1}$'s signed entirely blue. Removing optimal deletion sets for $x$ and $y$ leaves two directed disagreement sets of size at most $m$. Therefore
$$
d_{\rm Ham}(x,y)\le 2m+d(x)+d(y).
$$
Whenever $2(m+d)<j$, at most $\sum_{i=0}^{m+d}\binom ji$ signings have $d(x)\le d$. The same proofs for hosts avoiding a red $K_a$ and a blue $K_b$ use $m=R(a-1,b-1)-1$ for $a,b\ge3$.

## Evaluating the exponent

Write $H_2(p)=-p\log_2p-(1-p)\log_2(1-p)$, with endpoint values by continuity. For $j>2m$ the binomial lower-tail bound gives $2^{-j}\sum_{i\le m}\binom ji\le2^{-j(1-H_2(m/j))}$. Also $1-H_2(p)\ge(1-2p)^2/(2\ln2)$ because its second derivative on $(0,1)$ is at least $4/\ln2$, and both sides and their first derivatives agree at $1/2$. Sum $(j-2m)^2/(2n\ln2)$ and bound the sum below by the integral from $2m$ to $n-1$ when $n-1>2m$. This proves the second inequality of (1).

A sharper coefficient as a function of $q=n/m>2$ is
$$
F(q)=\int_{2/q}^1 x\,\bigl[1-H_2(1/(qx))\bigr]\,dx,
\qquad D_k(n)\ge n^2 F(q)-n.                                       \tag{2}
$$
The integrand, extended by zero on $[0,2/q]$, is increasing because its derivative on the rest of the interval is $1+\log_2(1-1/(qx))\ge0$. It takes values in $[0,1]$. Its left Riemann sum with mesh $1/n$ falls short of the integral by at most $1/n$, proving (2). In particular $F(q)>0$ for $q>2$. As $q\downarrow2$, expanding $1-H_2(p)$ at $p=1/2$ gives $F(q)\sim(1-2/q)^3/(6\ln2)$.

This also constrains the limsup of the actual roots. Write $A=\limsup M_k^{1/k}$. Suppose $2<b<A$ and fix $C>A$ large enough that $M_j/M_{j-1}\le C$ for all $j\ge3$. Such a constant follows from the bounded consecutive-ratio theorem. Let $s_k$ count the indices $3\le j\le k$ with $M_j/M_{j-1}\ge b$. Multiplying the successive ratios gives $M_k\le M_2 b^{k-2-s_k}C^{s_k}$, so
$$
 \limsup_{k\to\infty}\frac{s_k}{k}
   \ge \frac{\ln A-\ln b}{\ln C-\ln b}>0.
$$
At all those indices $D_j(M_j)/M_j^2\ge F(b)-1/M_j$. In particular, if these normalized losses tend to zero in natural density, then $A\le2$. [Conlon, Fox and Sudakov, remark after Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

## Missing every largest witness in a fair host

Fix a sequence $k\to\infty$ with $N=M_k$ and $N/M_{k-1}\ge2+\epsilon$. In a fair coloring of a complete graph on $L$ vertices, every specified $N$-set has probability $2^{-D_k(N)}$ of inducing *any* optimal $k$-avoider. There are at most $L^N$ candidates. For any fixed $\eta>0$, the probability of containing one tends to zero whenever
$$
\log_2 L\le \bigl(F(2+\epsilon)-\eta\bigr)N.
$$
Indeed $F$ is increasing, by the pointwise monotonicity of its integrand in $q$, and (2) gives an upper bound $2^{-\eta N^2+N}$. This applies in particular when $\log L=o(N)$. It treats all extremizers simultaneously, regardless of how many isomorphism types occur.

The same estimate can be imposed in the [infinite nested coloring](NESTED_RAMSEY_WITNESSES.md). Use its notation $S_k=(\sqrt2/e)k2^{k/2}$ and $N_j=\lfloor S_j e^{-5\ln j/j}\rfloor$ for the prefix lengths. At the jumps under consideration $N=M_k\ge(2+\epsilon)N_{k-1}>S_k$ eventually. Its conditional local-lemma bound increases the probability for any event on a given $N$-set by at most $\exp(o(N^2/k^4))$, uniformly in the finite top level. Testing all $N$-sets in the prefix through level $\lfloor c_\epsilon N\rfloor$ costs at most $\exp(O(c_\epsilon N^2))$ in number. With $c_\epsilon$ sufficiently small, the total failure probability at this $k$ is $\exp(-\Omega_\epsilon(N^2))$, summable since $N$ grows exponentially. Include these tests in the finite construction, truncating at its top level, and pass to the same compactness limit. Testing $\epsilon=1/i$ starting sufficiently late for each positive integer $i$ accommodates every fixed positive gap in one coloring. Combined with the ordered universality at level $N-1$, the first level containing any optimal $k$-avoider lies in $(c_\epsilon N,N-1]$ at these indices. [First occurrences and stabilization](ORDERED_UNIVERSAL_PREFIXES.md)

The proof provides no upper bound on the ratio at indices where the extremizers already occupy an exponentially small fraction $2^{-\Theta(M_k^2)}$ of the cube of edge colorings. It leaves the existence of the diagonal Ramsey root open.
