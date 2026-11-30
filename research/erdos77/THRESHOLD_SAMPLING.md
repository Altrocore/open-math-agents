# Sampling monochromatic cliques at the exact Ramsey threshold

Here R_k denotes the diagonal Ramsey number R(k,k) and M_k is one less. A true k-extremizer is a two-coloring on M_k vertices avoiding a monochromatic k-clique. All logarithms written as ln are natural.

Write \(R_k=M_k+1\), and let \(h_k\) be the minimum number of monochromatic \(K_k\)'s on exactly \(R_k\) vertices, over all two-colorings. It is positive. Here \(T_{k+1}\) counts monochromatic \(K_k\)'s in a \((k+1)\)-avoiding extremizer, minimizing over the extremizers. These two counts give the finite comparisons
\[
 \left(\frac{M_{k+1}}{R_k}\right)^k\le \frac{T_{k+1}}{h_k},
 \qquad 2^k h_{k+1}\le T_{k+1} \quad(k\ge3).
\]
For the first comparison take a random \(R_k\)-subset of a minimizing \((k+1)\)-extremizer. Each \(K_k\) survives with probability \((R_k)_k/(M_{k+1})_k\le(R_k/M_{k+1})^k\), and at least \(h_k\) survive in every sample. Here \(M_{k+1}\ge R_k\), as follows by adding one vertex to a \(k\)-extremizer. For the second comparison add one vertex to the minimizing \((k+1)\)-extremizer and color all its incident edges by independent fair bits. The larger graph contains at least \(h_{k+1}\) monochromatic \(K_{k+1}\)'s, all through the new vertex. Their expected number is \(2^{-k}T_{k+1}\). [Background on threshold multiplicity](https://www.mdpi.com/2227-7390/14/19/3553)

The following is a sufficient condition for convergence **to a base at least two**:
\[
 \sum_{k\ge3}\frac{1}{k^2}\ln^+\!\left(
       \frac{T_{k+1}}{h_k R_k^{k/(k-1)}}\right)<\infty .
\]
For convergence apply the first finite comparison to \(x_k=\ln M_k/(k-1)\). Then
\[
 x_{k+1}-x_k\le k^{-2}\ln\left(\frac{T_{k+1}}{h_k R_k^{k/(k-1)}}\right)
                   +\frac{\ln(R_k/M_k)}{k-1}.
\]
The last term is summable by the exponential lower bound on \(M_k\). Thus the positive variation of \(x_k\) is finite. Its nonnegativity gives convergence to a finite limit \(L\), and the Ramsey roots converge to \(\exp L\).

To see why \(L\ge\ln2\), put \(H_k=\ln h_k\ge0\). The second finite comparison gives
\[
 \sum_{k=a}^b\frac{\ln(T_{k+1}/h_k)}{k^2}
 \ \ge\ (\ln2)\sum_{k=a}^b\frac1k-\frac{H_a}{a^2}.
\]
Indeed the remaining sum of \((H_{k+1}-H_k)/k^2\) is bounded below by \(-H_a/a^2\) by summation by parts. Since \(\ln R_k/(k-1)\to L\), subtracting \(\sum_{k=a}^b\ln R_k/[k(k-1)]\) from both sides shows that \(L<\ln2\) would force divergence of the proposed series.

There is also a limitation on upper bounds obtained by iterating the first finite comparison alone. For \(b\ge a\ge3\), the second comparison and summation by parts give
\[
 \sum_{k=a}^b\frac{\ln(T_{k+1}/h_k)}{k}
 \ \ge\ (b-a+1)\ln2-\frac{H_a}{a}.
\]
Thus the resulting numerical upper estimate for the exponential base cannot be smaller than two, even if all the counts are known exactly. This concerns that particular estimate. Whether the series converges for the actual extremizers, and which value the unrestricted Ramsey root sequence approaches, remain open.

### A lower bound from sampling a true extremizer

Define the finite ratio
\[
 F_k=\frac{T_{k+1}}{h_k}\frac{(R_k)_k}{(M_{k+1})_k}\ge1.
\]
This is the least possible mean number of monochromatic \(K_k\)'s in a uniform \(R_k\)-subset of a true \((k+1)\)-extremizer, divided by the minimum in any coloring of \(R_k\) vertices. Accordingly \(F_k\) measures how much more often these cliques occur inside the larger extremizers.

For example \(F_3=2\). With \(R_3=6\), \(R_4=18\), the identity \(\binom n3-\tfrac12\sum_v d_v(n-1-d_v)\) for monochromatic triangles gives minima at least \(2\) and \(136\) on six and seventeen vertices respectively. Two disjoint red triangles attain the first value. The Paley coloring modulo \(17\), with nonzero square differences red, has red degree eight everywhere and avoids both colors of \(K_4\). It attains the second minimum within the required extremizers. Hence the expected count on six sampled vertices is \(136\binom63/\binom{17}3=4\).

There is an absolute \(c>0\) such that
\[
              M_b\ \ge\ c\,2^b\prod_{k=3}^{b-1} F_k^{-1/k}.
\]
In particular \(F_k=\exp(o(k))\) would imply \(\liminf R(k,k)^{1/k}\ge2\). Conversely, if the lower Ramsey root equals \(\sqrt2\), then \(\limsup F_k^{1/k}\ge\sqrt2\).

There is a localized bound. Put \(E_b=\ln M_b-(b/2)\ln2\). Uniformly for \(3\le a<b\),
\[
 \sum_{k=a}^{b-1}\frac{\ln F_k}{k}
 \ \ge\ \tfrac12(b-a)\ln2-E_b+\ln a-O(1).                 \tag{3}
\]
Thus along any sequence with \(M_b^{1/b}\to\sqrt2\), **every** preceding interval of length a fixed positive fraction of \(b\) contains an index \(k\) with \(F_k^{1/k}\ge\sqrt2-o(1)\). Under the stronger assumption \(M_b\le Cb2^{b/2}\), this holds on every preceding interval whose length tends to infinity and is at most \(b/2\). The minimum defining \(T_{k+1}\) means the excess applies to every true extremizer at the index found.

For the proof, \((R_k)_k/(M_{k+1})_k\ge (R_k/M_{k+1})^k\prod_{i=0}^{k-1}(1-i/R_k)\). Write \(\epsilon_k=-k^{-1}\sum_{i=0}^{k-1}\ln(1-i/R_k)\). Its series converges, since \(R_k\) grows exponentially and \(\epsilon_k=O(k/R_k)\). Using \(T_{k+1}\ge 2^k h_{k+1}\) gives
\[
 \frac{\ln F_k}{k}\ge\ln2+\frac{H_{k+1}-H_k}{k}
                         -\ln(M_{k+1}/M_k)-\epsilon_k .
\]
Summing by parts bounds the sum of the \(H\) terms below by \(-H_a/a\). Taking \(a=3\) gives the product bound. For a variable \(a\), the fair random coloring at order \(R_a\) gives \(h_a\le\binom{R_a}{a}2^{1-\binom a2}\). In particular
\[
 H_a/a \le \ln M_a-\ln a-\tfrac12a\ln2+O(1),
\]
by \(\binom{R_a}{a}\le(\mathrm e R_a/a)^a\). Substitution gives (3). The resulting restrictions follow from properties of actual colorings. A sufficiently strong upper estimate on \(F_k\) for those colorings is still needed to raise the unconditional lower bound.

### A finite bound for four-cliques

The next index satisfies
\[
                   \frac{17748}{3731}\le F_4\le\frac{1088}{123}.
\]
In particular \(F_4>4\). This bounds the ratio for the actual extremal order even though the argument only inspects sets of 42 vertices. Exoo's construction gives \(M_5\ge42\). The threshold is \(R_4=18\) and its minimum count is \(h_4=9\). [Exoo's 42-vertex coloring](https://doi.org/10.1002/jgt.3190130113) · [Piwakowski and Radziszowski, Theorem 1](https://www.cs.rit.edu/~spr/PUBL/paper40.pdf)

Take any \(K_5\)-avoiding coloring on \(n=42\) vertices and let \(s_j\) count its monochromatic \(j\)-sets. In each color every degree is at most 24, since \(R(4,5)=25\), so the red degrees \(d_v\) lie in \([17,24]\). The triangle identity gives \(s_3\le\binom{42}3-42(17)(24)/2=2912\). The common neighbors of a monochromatic triangle in its color all have the opposite color between them, or a \(K_5\) results. There are consequently at most four such neighbors. Counting triangles in four-cliques gives \(s_4\le s_3\). [McKay and Radziszowski on \(R(4,5)\)](https://users.cecs.anu.edu.au/~bdm/papers/r45.pdf)

For the lower bound blow up each vertex into an equal class, using fair independent internal edges. With four independently sampled class indices the monochromatic probability is
\[
 \frac{24s_4+18s_3+(5/2)\binom n2+n/32}{n^4}.
\]
Four distinct indices give the first term. For each monochromatic triangle there are 36 ordered assignments with exactly one index repeated, and its internal edge matches with probability \(1/2\). For an occupied pair of classes the splits \(2+2\) and \(3+1\) contribute \(6/4\) and \(8/8\). If all indices coincide, the probability is \(1/32\). The resulting density is at least \(1/33.77\) by the published lower bound on the asymptotic \(K_4\) multiplicity. Substituting \(s_3\le2912\) gives \(s_4\ge1566\) by integrality. Averaging over the 42-subsets of any true 5-extremizer puts its four-clique density between \(1566/\binom{42}4\) and \(2912/\binom{42}4\). Multiplying by \(\binom{18}4/9\) proves the bounds. [Grzesik, Lee, Lidický and Volec on the \(K_4\) density](https://doi.org/10.1017/S0963548322000074)

### When the sampling estimate also proves convergence

If \(\sum_{k\ge3}k^{-2}\ln F_k<\infty\), the diagonal roots converge to a base at least \(2\). One sufficient estimate is \(F_k\le\exp(O(k/(\ln k)^{1+\eta}))\) for some fixed \(\eta>0\). Under this hypothesis \(\sum_k k^{-3}\ln T_k<\infty\) and \(\ln T_k=o(k^2)\). These are statements about the minimum over true extremizers. A construction below shows how much the distinction from vertex-saturated colorings matters.

The convergence argument works with three experiments at the *same* order \(R_k\). Denote their expected numbers of monochromatic \(K_k\)'s by
\[
 O_k=T_{k+1}\frac{(R_k)_k}{(M_{k+1})_k},\qquad
 I_k=2^{-(k-1)}T_k,\qquad J_k=\frac{k-1}{2M_k}T_k.
\]
The first restricts a minimizing \((k+1)\)-extremizer to \(R_k\) uniform vertices. The second adds a vertex with fair independent incident edges to a minimizing \(k\)-extremizer. The third starts from the same host, clones a uniformly chosen vertex and gives the twin edge a fair random color. In the third experiment every new \(K_k\) contains both twins, since substituting the original root for its twin would otherwise give a forbidden clique. A given top clique generates one copy exactly when it contains the chosen root and the twin edge has the clique's color. This proves the formula for \(J_k\). All three expectations are at least \(h_k\).

Put \(U_k=O_k/J_k\) and \(V_k=O_k/I_k\). A weaker sufficient condition for **existence** is
\[
                 \sum_{k\ge3}\frac{\ln^+ U_k}{k^2}<\infty.                 \tag{4}
\]
Under (4) the limiting base is
\[
    2\exp\!\left(-\lim_{n\to\infty}\frac1n
                         \sum_{k=3}^{n-1}\frac{\ln V_k}{k}\right).         \tag{5}
\]
In particular, (4) together with \(\ln V_k=o(k)\) would give the explicit answer \(2\). The required estimates concern actual extremizers and remain unproved.

The same conclusions about existence and (5) hold if the signed series \(\sum_{k\ge3}\ln U_k/[k(k+1)]\) converges to a finite real number. This permits cancellation between overestimates and underestimates in the cloning comparison.

To prove this, set \(B_k=\ln M_k,\ Z_k=\ln T_k,\ x_k=B_k/k\), and
\[
 e_k=\ln\frac{(R_k)_k}{(M_{k+1})_k}+k(B_{k+1}-B_k).
\]
Factoring the falling factorials termwise gives \(|e_k|=O(k^2/M_k)\), using \(M_{k+1}\ge R_k\). All these errors are summable. Write \(y_k=x_k-Z_k/[k(k-1)]\). The definition of \(U_k\) gives the identity
\[
 y_{k+1}-y_k=
 \frac{2Z_k}{(k-1)k(k+1)}
 -\frac{\ln U_k+\ln((k-1)/2)-e_k}{k(k+1)} .
\]
The elementary bounds \(M_k\le4^k\) and \(1\le T_k\le\binom{M_k}{k-1}\) make \(y_k\) bounded. Its total negative variation is finite by (4), so it converges. Summing the identity and retaining the positive parts of \(\ln U_k\) on the right when solving for the \(Z_k\) sum gives \(\sum_k Z_k/k^3<\infty\).

Under the signed-series alternative, add its partial sums and the absolutely convergent sums of \((\ln((k-1)/2)-e_k)/[k(k+1)]\) to \(y_n\), with indices ending at \(n-1\). The identity makes the result nondecreasing and bounded. Its convergence gives both convergence of \(y_n\) and summability of \(Z_k/k^3\).

Let \(y=\lim y_k\). If \(x_k\ge y+\epsilon\) infinitely often for some \(\epsilon>0\), choose a fixed \(\delta>0\) small enough that \(x_k/(1+\delta)\ge x_k-\epsilon/4\) for all \(k\). Monotonicity of \(B_k\) makes \(x_j\ge x_k/(1+\delta)\) throughout \(k\le j\le(1+\delta)k\). For large \(k\) this gives \(Z_j/[j(j-1)]=x_j-y_j\ge\epsilon/2\) on the interval. Infinitely many disjoint such intervals would contradict \(\sum Z_j/j^3<\infty\). Since \(x_k\ge y_k\), it follows that \(x_k\to y\) and \(Z_k=o(k^2)\).

Finally the fair-extension identity is
\[
 B_{k+1}-B_k=(1-1/k)\ln2+
     (Z_{k+1}-Z_k-\ln V_k+e_k)/k.
\]
The mean of \((Z_{k+1}-Z_k)/k\) up to \(n\) tends to zero by summation by parts, since \(Z_n=o(n^2)\). This gives (5), including existence of its inner limit. For the criterion in \(F_k\), both \(U_k\) and \(V_k\) are at most \(F_k=O_k/h_k\). Summability of \(\ln F_k/k^2\) gives (4) and \(n^{-1}\sum_{k<n}(\ln F_k)/k\to0\), by splitting the sum at a fixed cutoff and then bounding its tail by the corresponding tail of the convergent series. Equation (5) now gives a base at least two.

### Many largest cliques of both colors at the true exponential rate

For any integer sequence \(q=q(k)\to\infty\) with \(q=o(k)\), there are vertex-saturated \(K_k\)-avoiding colorings on at least \(M_{k-q}\) vertices in which each color has at least
\[
                          2^{(1/8-o(1))kq}
\]
cliques of size \(k-1\). Vertex saturation means that adding one vertex with any incident colors creates a monochromatic \(K_k\). Their orders \(n_k\) satisfy \((n_k/M_k)^{1/k}\to1\) by the [bounded consecutive-ratio theorem of Conlon, Fox and Sudakov](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf). Choosing \(q=\lfloor k/\ln k\rfloor\) makes the series of the log counts divided by \(k^3\) diverge for each color. Thus saturation and agreement of the exponential rates allow behavior excluded by (4) for the *minimizing true extremizers*. The construction supplies no counterexample to (4) at those exact orders.

Here are the details. Set \(p=\lfloor q/2\rfloor\). We first construct a graph of red clique number \(p\), blue clique number less than \(2p\), and at least \(2^{(1/4-o(1))p^2}\) red \(p\)-cliques. Use \(N=\lfloor2^{3p/4-\sqrt p}\rfloor\) ordered positions. Independently at each position choose a uniform pair \((a,f)\) in a binary \(p\)-space and its dual, subject to \(f(a)=1\). For \(i<j\) the pair \(ij\) is red if \(f_j(a_i)=0\). The first coordinates of a red clique are independent, since the matrix of pairings is triangular with unit diagonal. Thus its size is at most \(p\). This is Bradač's ordered construction. [Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

Given \(r\) independent previous first coordinates, the next first coordinate is outside their span with probability \((2^p-2^r)/(2^p-1)\). Conditional on that, its functional vanishes on their span with probability \(2^{-r}\). A fixed \(p\)-tuple is therefore red with probability at least \(c\,2^{-\binom p2}\), where \(c=\prod_{j\ge1}(1-2^{-j})>0\). The expected number \(X\) of red \(p\)-cliques is at least \(2^{(1/4-o(1))p^2}\).

For a prescribed blue tuple, track the dimension \(r\) spanned by its first coordinates. A rank increase with all required blue incidences has probability at most \(2^{-r}\). A rank-preserving step first selects a coordinate in the span with probability at most \(2^r/(2^p-1)\). Of the \(2^{p-1}\) functionals available at that coordinate, at most \(2^{p-r}\) agree with the specified values on the earlier span. Thus such a step has probability at most \(2/(2^p-1)\). For a \(2p\)-tuple ending at rank \(r\), the product of the rank-increase bounds is \(2^{-\binom r2}\); the other \(2p-r\) steps each cost \(2^{-p+O(1)}\). Summing over at most \(2^{2p}\) rank patterns and using \(pr-\binom r2\le p(p+1)/2\) gives blue probability at most \(2^{-3p^2/2+O(p)}\). Hence the expected number \(Y\) of blue \(2p\)-cliques is at most \(2^{-2p^{3/2}+O(p)}\).

Opposite-color clique events on fixed tuples are incompatible if they share two or more positions. They are independent when disjoint. If they share one position, they are conditionally independent given its label, and each conditional probability is constant in that label. Indeed simultaneous linear changes of basis act transitively on admissible labels and preserve every pairing: use the first vector followed by a basis of the kernel of its functional. Therefore \(\mathbb E[XY]\le\mathbb E[X]\mathbb E[Y]\). Since \(Y\) is integer-valued,
\[
 \mathbb E[X\mathbf1_{\{Y=0\}}]\ge\mathbb E[X]-\mathbb E[XY]
                    \ge(1-o(1))\mathbb E[X].
\]
This gives a single coloring with the asserted abundance and both caps.

For \(s=k-O(q)\), join \(\lfloor s/p\rfloor\) copies of this coloring with all cross edges red, adding a red clique of the residual size joined in red if needed. Call the result \(D_s\). Its red cap is exactly \(s\) and its blue cap is at most \(q-1\). Choosing a red \(p\)-clique independently in every copy gives at least \(2^{(1/8-o(1))kq}\) red \(s\)-cliques because \(p/q\to1/2\) and \(p=o(k)\).

Take a true \((k-q)\)-extremizer and join it in blue to \(D_{k-q-1}\), obtaining \(A\) with red cap \(k-q-1\) and blue cap at most \(k-2\). Separately, swap colors in \(D_{k-2}\) and join it in blue to a red \(K_q\). The resulting \(B\) has red cap \(q\) and blue cap \(k-1\), with the asserted number of blue top cliques. Finally join \(A\) to \(B\) in red. Every red top clique in \(D_{k-q-1}\) extends using the fixed red \(K_q\) in \(B\). The resulting graph has both caps \(k-1\) and all the required copies. Keep adjoining vertices while avoidance is possible. The order is bounded by \(M_k\), so this reaches a vertex-saturated graph and preserves all the copies already counted.
