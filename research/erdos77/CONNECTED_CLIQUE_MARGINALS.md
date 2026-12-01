# Concentration of maximum-clique marginals in connected saturated colorings

Write \(M_j=R(j,j)-1\). For \(r\ge4\) and \(1\le h<\lfloor r/2\rfloor\), there is a vertex-saturated coloring \(G\) with both clique numbers equal to \(r\), containing a true extremizer on \(M_{r-h+1}\) vertices. For every pair of probability laws on red and blue \(r\)-cliques that give the same law \(\mu\) for a uniformly chosen clique vertex, one fixed set \(P\) satisfies
\[
                         \mu(P)=\frac{2h}{r+h}.
\]
For \(h=o(r)\), the set \(P\) has order \(\exp(o(r))\), while \(\log |G|=\log M_{r+1}-O(h)\). If also \(h\to\infty\), both color graphs have vertex connectivity at least \(\exp[(1/2-o(1))h\log(r/h)]\). The constructed order is a lower bound on the exact extremal order. Whether the same concentration can occur at \(M_{r+1}\) remains open. All logarithms are natural.

## Five saturated parts

A coloring with positive red and blue clique caps \(u,v\) is vertex-saturated if adjoining any one vertex violates a cap, for every choice of its incident colors. Equivalently, for every red-blue marking of its vertices there is a red \(u\)-clique among the red marks or a blue \(v\)-clique among the blue marks. A true \((u,v)\)-extremizer has order \(R(u+1,v+1)-1\) and satisfies this property. In particular both maxima are attained, by taking the two constant markings.

Set \(a_1=b_1=\lfloor r/2\rfloor\) and \(a_2=b_2=\lceil r/2\rceil\). Use a true extremizer at each of the following pairs of caps.

| Part | \(X\) | \(A\) | \(B\) | \(C\) | \(D\) |
|---|---:|---:|---:|---:|---:|
| Red cap | \(r-h\) | \(h\) | \(h\) | \(a_1\) | \(a_2\) |
| Blue cap | \(r-h\) | \(b_1\) | \(b_2\) | \(h\) | \(h\) |

Give all edges between two parts the same color. The red pairs form the cycle \(X,A,C,D,B,X\). All five remaining pairs are blue and form another five-cycle. Write \(P=A\cup B\cup C\cup D\).

Each color clique meets at most two parts because both cycles are triangle-free. Along a red edge of the cycle the two red caps sum to \(r\) precisely on \(XA,XB,CD\). Along a blue edge the two blue caps sum to \(r\) precisely on \(XC,XD,AB\). Every other sum is at most \(h+\lceil r/2\rceil<r\). Each of the six specified pairs attains its sum using maximum cliques in its two parts.

To check saturation, mark the vertices arbitrarily and apply the partition property separately inside each part. Assign each part a color in which it supplies a maximum clique with marks of that color. If \(X\) is red and at least one of \(A,B\) is red, the two parts supply a red \(r\)-clique. If \(X\) is red and both \(A,B\) are blue, \(AB\) supplies a blue \(r\)-clique. If \(X\) is blue, use a blue \(C\) or \(D\) with \(X\), or the two red parts \(CD\). This proves the partition property for \(G\).

The same caps and saturation proof hold at \(h=\lfloor r/2\rfloor\). Additional pairs of parts can then support maximum cliques. For example, when \(r=2h\) all five parts have caps \((h,h)\). Choosing a uniformly random edge in each color's cycle and sampling its endpoints' internal maximum cliques from local common-marginal laws gives a common law with mass \(1/5\) on each part. The exact mass formula below uses the strict inequality on \(h\).

## The block masses are forced

The partition property ensures that common vertex marginals exist. Indeed, disjoint convex hulls of the red and blue normalized maximum-clique indicators would give a strict separating vertex weight. Marking vertices according to which side of the separating level their weights lie on contradicts the partition property. A point in the intersection gives the required two laws. [Finite separation proof](WEIGHTED_SPINE_TRANSFER.md#two-distributions-on-maximum-cliques) · [Lean statement](CommonCliqueMarginals.lean)

Fix any pair of such laws. Let \(p_R,p_B\) be the respective probabilities that the sampled clique meets \(X\). Each such clique takes exactly \(r-h\) vertices from \(X\), so the common value \(\mu(X)\) gives \(p_R=p_B=p\). A red top clique meeting \(X\) takes \(h\) vertices from \(A\cup B\), and the other red top cliques have support \(CD\). The blue top cliques meeting \(X\) avoid \(A\cup B\), and the remaining blue top cliques lie entirely in \(A\cup B\). Equating the two computations of \(\mu(A\cup B)\) gives \(ph/r=1-p\). Thus
\[
 p=\frac r{r+h},\qquad
 \mu(X)=\frac{r-h}{r+h},\qquad
 (\mu(A),\mu(B),\mu(C),\mu(D))
   =\frac{h}{r(r+h)}(b_1,b_2,a_1,a_2).
\]
For example, the blue support \(AB\) has probability \(1-p\) and contributes \(b_1/r\) of its mass to \(A\). The red support \(CD\) gives the last two coordinates the same way. These identities specify total mass on each part. Distributions inside general extremal parts may vary.

The effective support measured by collision probability therefore satisfies
\[
       \frac1{\sum_v\mu(v)^2}\ \le\ |P|\left(\frac{r+h}{2h}\right)^2,
\]
by Cauchy–Schwarz on \(P\). The Shannon entropy \(H(\mu)=-\sum_v\mu(v)\log\mu(v)\) satisfies a separate bound. With \(\theta=2h/(r+h)\) and binary entropy \(H_2\) in nats, conditioning on membership in \(P\) gives
\[
 \log |G|-H(\mu)\ \ge\ \theta\log(|G|/|P|)-H_2(\theta).
\]
The order estimates below make the right side \(\Omega(h)\) when \(h=o(r)\), since \(\log |G|=\Omega(r)\), \(\log |P|=o(r)\), and \(H_2(\theta)=O((h/r)\log(r/h))=o(h)\).

## Order and connectivity

The central part gives \(|G|\ge M_{r-h+1}\), and its caps give \(|G|\le M_{r+1}\). The bounded ratio of consecutive diagonal Ramsey numbers gives an absolute \(D\) with \(M_{r+1}/M_{r-h+1}\le D^h\). The ordinary random-coloring lower bound gives \(\log M_{r+1}=\Omega(r)\), so for \(h=o(r)\) the two normalized logarithms differ by \(o(1)\). [Conlon, Fox and Sudakov, remark after Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf#page=14)

The vertex connectivity in either color is the minimum of \(|U|+|V|\) over nonadjacent pairs \(U,V\) of parts in that color's cycle. Deleting both parts of such a pair leaves the other three disconnected. Conversely, a deletion smaller than the claimed minimum can empty at most two adjacent parts. The surviving parts then form a connected path or cycle with at least three parts. All edges between consecutive parts are present, which also connects vertices within any surviving part through a neighboring part.

For the peripheral sizes let \(b\) be either rounded half of \(r\). Each relevant order is \(R(h+1,b+1)-1\). The binomial Ramsey bound makes its logarithm at most \(h\log(e(b+h)/h)\), so \(\log |P|=o(r)\) whenever \(h=o(r)\). If \(h\to\infty\) and \(h=o(r)\), put \(L=\log(b/h)\), \(\pi=2hL/b\), and take
\[
       m=\left\lfloor\exp\!\left[\tfrac h2(L-\log(2L)-1)\right]\right\rfloor .
\]
Color the edges on \(m\) vertices red independently with probability \(\pi\), which lies in \((0,1)\) eventually. The expected number of red \((h+1)\)-cliques is at most \(m^{h+1}\pi^{h(h+1)/2}\le e^{-h(h+1)/2}\). The expected number of blue \((b+1)\)-cliques is at most \(m^{b+1}e^{-\pi b(b+1)/2}\le e^{-(b+1)hL/2}\) for all large \(r\). Their sum is below one. Thus every peripheral part has order at least \(\exp[(1/2-o(1))h\log(r/h)]\), and the exponential-order central part exceeds this lower bound as well. The connectivity formula proves the claimed lower bound in both colors.

## A constant fraction of the exact order

For \(h=1\), the peripheral pieces are monochromatic cliques of orders \(b_1,b_2,a_1,a_2\). Thus \(|P|=2r\), \(|G|=M_r+2r\ge M_{r+1}/D\), and both color graphs have vertex connectivity at least \(2\lfloor r/2\rfloor\) for large \(r\). Every peripheral vertex has mass exactly \(1/[r(r+1)]\). For \(A,B\) this follows from the blue clique on \(AB\), which takes every vertex there each time this support is used. The red clique on \(CD\) does the same for \(C,D\). Hence every common law has collision effective support at most \(r(r+1)^2/2\), polynomial in the clique cap even at a constant fraction of the exact extremal order.

A two-part version gives order greater than \(M_{r+1}/2\). Join a true extremizer of caps \((r-1,r)\) by red edges to a blue \(K_r\). The red cap is \(r\) and the blue cap is \(r\). For any vertex marking, if both parts supply red marked maximum cliques, their red join attains \(r\). Otherwise a part supplies a blue marked \(K_r\). This proves saturation. Pascal's inequality \(R(r+1,r+1)\le2R(r,r+1)\) gives the order claim. Every red maximum clique takes one vertex from the blue \(K_r\), so any common law puts mass \(1/r\) on these \(r\) vertices and has collision effective support at most \(r^3\). The blue graph of this two-part construction is disconnected.
