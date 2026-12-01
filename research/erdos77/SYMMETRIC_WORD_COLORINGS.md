# Coordinate-permutation symmetry forces large monochromatic cliques

Fix an alphabet of size $q\ge2$. Let the vertices be a set of length-$m$ words closed under every permutation of the coordinates. Assume that the red–blue edge coloring is invariant under applying the same coordinate permutation to both endpoints. Let $K\ge1$ be the maximum monochromatic clique size.

**Theorem.** The order of every such coloring is at most $\exp(O_q(\sqrt K\log(K+1)))$. More generally, for every fixed integer $d\ge2$, its order is at most $\exp(O_{q,d}(K^{1/d}\log(K+1)))$. In particular, even allowing the word length and the coloring rule to vary with $K$, the logarithm of the order is $o(K)$. This rules out a positive diagonal Ramsey exponent in this class of constructions over a fixed alphabet.

The edge rule can be any function of joint types. No assumption of finite-state aggregation, an algebraic formula, or a fixed formula across word lengths is needed.

## Joint types and individual orbits

For an ordered pair of words $x,y$, its joint histogram records, for each ordered symbol pair $(a,b)$, the number of coordinates with $x_i=a$ and $y_i=b$. Two ordered word pairs have the same joint histogram exactly when one is obtained from the other by applying one common permutation of coordinates. To construct the permutation, match the positions in each ordered symbol-pair class independently. Thus the color of an edge is determined by this histogram. Interchanging the two endpoints transposes the histogram and preserves the edge color.

Every coordinate-permutation orbit of a word consists of all words with its symbol counts. Fix a nonconstant orbit. Let $t=m-\max_a n_a$, where $n_a$ is its count of symbol $a$. Choose a most frequent symbol $a$, and let $b$ be the count of a second most frequent symbol. Then $t\ge1$ and $b\ge t/(q-1)$.

First choose $\lfloor m/t\rfloor$ pairwise disjoint supports of size $t$. On each support, put the required counts of all symbols other than $a$, and elsewhere use $a$. Every two resulting words have the same joint histogram. For a symbol $z\ne a$, the entries at $(z,a)$ and $(a,z)$ both equal $n_z$, the entry at $(a,a)$ is $m-2t$, and all other entries are zero. This calculation applies when there are at least two supports. If $t>m/2$ there is only one support and the singleton clique already suffices. It follows in every case that $\lfloor m/t\rfloor\le K$, or
$$
m<(K+1)t.
$$

## A quadratic clique from two frequently available symbols

Assume $b\ge10$ and let $L$ be the largest power of two at most $b/5$. Thus $L\ge2$ and $L>b/10$. Use $a$ and a second most frequent symbol as a binary alphabet. In words with the same composition using only these symbols on the varying coordinates, both off-diagonal histogram counts equal half the Hamming distance there. The diagonal entries are then determined by the symbol counts. Freezing all remaining coordinates identically leaves the Hamming distance as the only parameter affecting the joint histogram.

There are $2L-1$ binary words of length $2L$, each of weight $L$, with every pair at Hamming distance $L$. Index the coordinates by the elements of a vector space of order $2L$ over $\mathbb F_2$ and take the evaluations of all its nonzero linear forms. Every nonzero form is one on exactly half the coordinates, and two distinct forms have a nonzero difference.

For each $j=1,\ldots,5$, there is a pair in the orbit at distance $jL$ that is identical outside the two chosen symbols. Use two of these evaluation words repeated $j$ times, then add identical filler to restore the full symbol counts. This uses $jL\le b$ occurrences of each chosen symbol, so the filler exists. The histogram for a distance $jL$ is independent of the choice of pair.

Color the integers $1,\ldots,5$ by the colors of these pairs. There are positive integers $u,v$ with $u,v,u+v$ the same color and $u+v\le5$. For an elementary check, call the color of 1 red. If there is no same-color sum, 2 must be blue from $1+1=2$, 4 must be red from $2+2=4$, and 3 must be blue from $1+3=4$. Both possible colors of 5 now give a same-color sum, using $1+4=5$ or $2+3=5$.

Take two disjoint varying blocks. In the first, use any evaluation word repeated $u$ times, and in the second use any evaluation word repeated $v$ times. The remaining coordinates are common filler, which exists since $(u+v)L\le b$. Among the $(2L-1)^2$ resulting words, the distance between distinct words is $uL$, $vL$, or $(u+v)L$, according to which blocks differ. All pairs therefore have the same color. This proves $K\ge(2L-1)^2\ge L^2>b^2/100$. When $b<10$ the bound $b\le10\sqrt K$ already holds, so it holds for every nonconstant orbit.

## Bounding the full vertex set

The number of words in the orbit is at most $\binom mt(q-1)^t$. Using $t\le(q-1)b$ and $m<(K+1)t$, its logarithm is at most
$$
t\log\!\left(\frac{e(q-1)m}{t}\right)
\le 10(q-1)\sqrt K\log\!\big(e(q-1)(K+1)\big).
$$
If the vertex set contains a nonconstant orbit, that orbit gives $m<10(q-1)(K+1)\sqrt K$. There are at most $(m+1)^q$ possible symbol-count vectors. Summing the orbit orders adds at most $q\log(m+1)=O_q(\log(K+1))$ to the logarithmic bound. If there is no nonconstant orbit, the only vertices are constant words, of which there are at most $q$. This proves the elementary bound for every invariant vertex set.

## More varying blocks

Fix $d\ge2$. The finite sums theorem supplies $F=F(d,2)$ such that any two-coloring of $1,\ldots,F$ has positive integers $u_1,\ldots,u_d$ whose nonempty subset sums are all in that interval and have one color. Take the largest power of two $L\le b/F$ when $b\ge2F$. Color those integers by the corresponding Hamming distances $jL$ as above. Use $d$ independent evaluation-word blocks, with the $i$th block repeated $u_i$ times. A pair's distance is $L$ times the sum of the repetition factors over exactly the blocks where the words differ. The distance is always of the chosen color. The total number of occurrences of either varying symbol is $L\sum_i u_i\le b$, so identical filler restores the full type. There are $(2L-1)^d$ words in the resulting monochromatic clique. [Graham and Rothschild, *Ramsey's theorem for n-parameter sets*, finite sums corollary](https://fanchung.ucsd.edu/ron/papers/71_04_n_ramsey.pdf)

Thus $b\le2F K^{1/d}$, also when $b<2F$. Substituting this bound for $10\sqrt K$ gives the stated improvement for each fixed $d$. In particular, for every $\alpha>0$, the logarithmic order is $O_{q,\alpha}(K^\alpha)$ by taking $d>1/\alpha$. Equivalently, one can take the infimum of $2F(d,2)K^{1/d}$ over $d\ge2$ in the bound for $b$. Thus increasing the number of varying blocks gives the uniform upper bound $\log |V|\le K^{o(1)}$ as $K\to\infty$, without needing a quantitative growth estimate for $F(d,2)$.

## Restricting one type class

A sparse code can evade the full-orbit argument, but polynomially dense restrictions at linear minority weight still cannot give an exponential lower bound. Let a coordinate-invariant coloring be defined on a whole type class, and let $S$ retain a fraction $\rho$ of that class. Apply a uniform coordinate permutation to a monochromatic clique of size $Q$ in the whole class. Every vertex in the clique has a uniform image on the class, so the expected intersection with $S$ is $\rho Q$. Some translated clique therefore has at least $\rho Q$ vertices in $S$. In particular, if $t\ge c m$ and $\rho\ge m^{-A}$ for fixed $c>0$ and $A\ge0$, choose any fixed $d>A+1$. The finite sums construction then gives a monochromatic clique of order $\Omega_{q,c,d}(m^{d-A})$ in $S$, while $\log|S|\le m\log q$.

## Scope of the obstruction

Classical Shannon capacity counts independent sets in strong graph powers and can have subtle behavior even for fixed seed graphs. This result instead constrains two-colorings of simultaneous coordinate orbits. For example, a rule that takes an edge color from the first differing coordinate uses the order of coordinates, and a construction that retains a selected code may break closure of the vertex set under coordinate permutations. Neither is covered. The theorem applies to a full constant-composition class and to any union of such classes, even when the input alphabet carries a small critical Ramsey coloring and the rule reads its entire joint histogram. [Alon and Lubetzky, *The Shannon capacity of a graph and the independence numbers of its powers*](https://arxiv.org/abs/cs/0608021)
