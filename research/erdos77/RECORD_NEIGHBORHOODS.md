# Neighborhoods in Ramsey colorings at growth records

Write $M_k=R(k,k)-1$ for $k\ge2$ and $a=\limsup_{k\to\infty}k^{-1}\log M_k$. Logarithms are natural. There are indices $k_i\to\infty$ and $a_i\to a$ such that
$$
M_j\le M_{k_i}\exp[-a_i(k_i-j)]\qquad(2\le j\le k_i).
\tag{1}
$$
Take successive maxima of $\log M_k-a_i k$ for slopes $a_i<a$ increasing to $a$. For each slope these maxima are unbounded, so one can take increasing indices with positive record values. Their logarithmic rates converge to $a$. Fix any extremal coloring on $n=M_{k_i}$ vertices at these indices.

**Theorem.** Fix $0<p,q\le1$ with $pq>e^{-a}$. Let $S,T$ be any two sets of vertices, and put $L=\min(\log|S|,\log|T|)$. Consider the vertices $z$ that send red edges to at least $p|S|$ vertices of $S$ and blue edges to at least $q|T|$ vertices of $T$. If $L/\log(e+k_i/L)\to\infty$, their number is at most
$$
 n\exp\!\left[-\Omega_{p,q,a}\!\left(\frac{L}{\log(e+k_i/L)}\right)\right].
\tag{2}
$$
The bound is uniform over the two sets. In particular, if each set has at least $n^\eta$ vertices for a fixed $\eta>0$, at most $n^{1-\delta}$ vertices meet both degree conditions, for some $\delta>0$ depending only on $a,p,q,\eta$. The same argument gives an explicit bound purely in terms of $R(k-t,k-t)$ for any host avoiding a monochromatic $K_k$, before taking records.

For example, along the records in (1), **every** two sets of size at least $n^{1/10}$ have at most $n^{1-1/50000}$ vertices that are at least 90 percent red toward the first and at least 90 percent blue toward the second, for all sufficiently large $i$. This uses only the classical exponential diagonal bounds. The sets may overlap. With larger lower bounds on the growth rate, (2) applies to smaller products $pq$.

## Finding cliques with a large common neighborhood

For one color, let $S,B$ be nonempty vertex sets. Degrees count edges without loops, and the density $d(S,B)$ divides their ordered incidence count by $|S||B|$, also when the sets overlap. Suppose the host avoids $K_k$ in the opposite color and $d(S,B)\ge p$. Fix $0<d<p\le1$, $N=|S|\ge2$, and put
$$
 c=1-\frac{\log(1/p)}{\log(1/d)}.
$$
Whenever $pN^c>R(t,k)-1+1/t!$, there is a clique of size $t$ in the chosen color in $S$ with at least $|B|d^t$ common neighbors of that color in $B$.

Indeed, draw $s=\lceil\log N/\log(1/d)\rceil$ vertices of $B$ independently with replacement and take their common neighborhood $X$ in $S$. Convexity gives $\mathbb E|X|\ge Np^s\ge pN^c$. If all chosen-color $t$-cliques had fewer than $|B|d^t$ common neighbors, the expected number of them in $X$ would be at most $\binom Nt d^{ts}\le1/t!$. Deleting one vertex per such clique leaves at most $R(t,k)-1$ vertices, since the opposite color already avoids $K_k$. Taking expectations gives the contradiction. This is a dependent random choice argument. [Fox and Sudakov, *Dependent Random Choice*](https://arxiv.org/abs/0909.3271)

Let $B$ now be the set of vertices meeting both degree conditions in (2). Suppose it is nonempty. Choose $d<p$, $f<q$ with $df>e^{-a}$. Apply the lemma in red from $S$ into $B$, and call the common neighborhood $B'$. Every vertex of $B'$ still sends at least $q|T|$ blue edges to $T$. Apply the lemma in blue from $T$ into $B'$. The resulting common neighborhood has at least $|B|(df)^t$ vertices. Its vertices all join the first clique in red and the second in blue. A monochromatic $K_{k-t}$ there would extend to a monochromatic $K_k$ in the host. In particular for $k-t\ge2$,
$$
 |B| (df)^t\le M_{k-t}. \tag{3}
$$
This conclusion about the actual Ramsey numbers does not use (1). The final neighborhood is disjoint from each root clique, as edges have no loops. Equation (1) gives $|B|/n\le\exp[-(a_i+\log(df))t]$.

For completeness, write $D=\log(e+k/L)\ge1$ and take $t=\lfloor\gamma L/D\rfloor$ for a sufficiently small constant $\gamma>0$. Here $L\le\log n\le k\log4$. The binomial Ramsey upper bound gives
$$
 \log R(t,k)\le t\log(e(1+k/t))\le
 \gamma L\left(4+\log(1/\gamma)\right).
$$
For the second inequality use monotonicity of $u\log(e(1+k/u))$, put $u=\gamma L/D$, and use $1+(k/L)D/\gamma\le(e+k/L)D/\gamma$ for $0<\gamma\le1$. Choose $\gamma$ so that $t<k/2$ and the coefficient of $L$ is strictly smaller than both one-color constants $c$. This verifies the hypotheses of both applications for large $L$. Since $a_i+\log(df)$ has a positive limit, (2) follows.

For the 90 percent example take $d=f=7/8$ and $t=\lfloor k/2000\rfloor$. The inequalities $(10/9)^5<(8/7)^4$ and $\log(8/7)<13/96$ give $c>1/5$ and $1/3+2\log(7/8)>1/16$. The classical lower bound gives $a_i>1/3$ and $\log n>k/3$ eventually. The logarithm of the binomial upper bound for $R(t,k)$ is at most $(k/2000)\log(2001e)<9k/2000$, while $\log N^c>k/150$. Finally $t\ge k/2048$ eventually and $\log n\le k\log4<3k/2$. Substitution in (3) proves the displayed saving. [Classical lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

## What an observer sees at fixed scales

Let $W$ be any cut-metric limit of a subsequence of the colorings in (1), with its values representing red probabilities. For almost every $z$, put $U(z)=\operatorname{ess\,sup}_x W(x,z)$ and $l(z)=\operatorname{ess\,inf}_x W(x,z)$. Then
$$
 U(z)(1-l(z))\le e^{-a}\qquad\text{almost everywhere}. \tag{4}
$$
To see this, fix two dyadic intervals $I,J$ of positive length. In a representation where the rearranged step graphons converge to $W$ in cut norm, the integrals over $I$ and $J$ of each column converge in $L^1$ as functions of $z$. For instance, integrating the positive and negative parts of the signed column error bounds its $L^1$ norm by twice the cut norm. To obtain actual vertex sets even if a vertex cell straddles an interval, include each vertex independently with probability equal to the fraction of its cell in the interval. Concentration and a union bound over the $n$ vertices give simultaneous degree errors $o(n)$ and sizes $(|I|+o(1))n,(|J|+o(1))n$. A positive-measure set of columns whose two normalized averages have product greater than $e^{-a}$ would therefore give a linear-size set $B$ for some fixed rational $p,q$ with $pq>e^{-a}$. This contradicts (2). Intersect the full-measure conclusions for the countable choices of $I,J$ and use dyadic differentiation on the two row variables to get (4). [Lovász and Szegedy, *Limits of dense graph sequences*](https://arxiv.org/abs/math/0408173)

In particular the essential range in each column has width at most $e^{-a}$, since $U-l\le U(1-l)$. The constant graphon $1/2$ satisfies (4) at every rate allowed by the binomial Ramsey upper bound. Equation (2) additionally constrains finite sets occupying a vanishing fraction of the host; those sets disappear in a cut limit.

## Extracting colorings with both probabilities bounded away from zero

For this section fix any exponent $a>0$. There is a one-color version inside **any** coloring on $n\ge e^{ak}$ vertices with both clique sizes at most $k$. Fix $0<b<a/2$ and choose a nonempty induced subgraph $V$ maximizing
$$
 |V|\exp[-b(\omega_R(V)+\omega_B(V))].
$$
Put $v=|V|$ and $h=\max(\omega_R(V),\omega_B(V))$. Comparison with the original coloring gives
$$
 \log v\ge (a-2b)k+b(\omega_R(V)+\omega_B(V))\ge(a-b)h.
$$
Thus $v\ge e^{(a-2b)k}$ and the exponential rate per unit of its own larger cap loses at most $b$. If $C$ is a $t$-clique of either color in $V$, its common neighborhood in that color has at most $v e^{-bt}$ vertices. For a nonempty neighborhood its clique cap in the chosen color is at most $\omega_c(V)-t$; compare its value in the same maximization.

For either color, every $S\subseteq V$ of size $v^\eta$ or larger has at most $v^{1-\delta}$ vertices sending at least $p|S|$ edges of that color into $S$, whenever $p>e^{-b}$ and $\eta>0$ are fixed. Apply the one-color lemma with $e^{-b}<d<p$, target equal to the exceptional vertices, opposite forbidden size $k+1$, and $t$ a sufficiently small fixed fraction of $k$. The available exponential lower bound on $v$ justifies that choice. Using the common-neighborhood bound gives an exceptional fraction at most $(e^bd)^{-t}$. The preceding cut-limit argument applied to each color now yields
$$
 1-e^{-b}\le W(x,y)\le e^{-b}\qquad\text{almost everywhere}
$$
for every limit of these extracted subgraphs. In particular, each color has positive edge probability almost everywhere. This lets one look for almost-maximal growth among sequences with an explicit bound on both edge probabilities at fixed scales. Proving that such sequences have a common growth rate remains open.


## A uniform reduction for both exponential growth rates

For $b>0$ let $M_k^{(b)}$ be the largest order of a coloring with no monochromatic $K_k$ such that **every** monochromatic clique $C$ has at most $|V|e^{-b|C|}$ common neighbors of its own color. A single vertex counts as a clique of each color. This is a condition on a single finite coloring. For every $k\ge2$,
$$
 e^{-2b(k-2)}M_k\ \le\ M_k^{(b)}\ \le\ M_k. \tag{5}
$$
Indeed, apply the preceding maximization to an $M_k$-vertex witness. Both clique sizes of the full witness are at most $k-1$. Each clique size in the nonempty maximizing graph is at least one. Comparison of the two scores gives $v\ge M_k e^{-2b(k-2)}$ and the common-neighborhood argument makes the maximizing graph eligible. The same comparison shows that **every** induced subset $X$ whose red and blue clique sizes drop by a total of at least $t$ has $|X|\le v e^{-bt}$.

For $b\downarrow0$, the lower and upper limits of $k^{-1}\log M_k^{(b)}$ converge respectively to the lower and upper limits of $k^{-1}\log M_k$. Each error is at most $2b$. In particular, if the restricted sequence converges in logarithmic rate for arbitrarily small fixed $b>0$, then the unrestricted diagonal Ramsey root converges, and its logarithm is the limit of those restricted rates as $b\downarrow0$. This follows by sandwiching the unrestricted oscillation between zero and $2b$ for each such $b$. It still requires a proof of convergence for this restricted family.

The finite double count underlying the dependent random choice argument is [checked in Lean](AnchorCount.lean). It applies to any incidence relation and any family of nonempty forbidden subsets. Its conclusion forces one member of the family to have a large common neighborhood when the sum of the degree powers exceeds the stated threshold.

[The Lean extraction theorem](ReservoirExtraction.lean) chooses a nonempty subset maximizing the weighted order for the two actual induced clique numbers. Its simultaneous bound applies to each subset when the sum of its clique sizes drops. Equation (5) and the limit arguments are deductions in the text.

## Why the fixed-graphon limit fails to transfer even on true extremizers

Let $H_k$ be **any** coloring on $n\ge e^{ak}$ vertices avoiding a monochromatic $K_k$, for some fixed $a>0$. Make a graphon $W_k$ by replacing each vertex with a class of measure $1/n$, copying every edge color between classes, and using probability $1/2$ inside every class. Write $p_t(W_k)$ for the probability that $t$ sampled vertices form a monochromatic clique, $e_t=\binom t2$, and $h_k$ for the largest monochromatic clique size in $H_k$. Then for a constant $q(a)<1$,
$$
 \lim_{t\to\infty}p_t(W_k)^{1/e_t}=2^{-1/h_k},
 \qquad
 \limsup_{k\to\infty}p_k(W_k)^{1/e_k}\le q(a)<1. \tag{6}
$$
More precisely, for every sequence of sample sizes $t_k\to\infty$,
$$
 p_{t_k}(W_k)^{1/e_{t_k}}\longrightarrow1
 \qquad\Longleftrightarrow\qquad t_k/k\longrightarrow\infty. \tag{7}
$$

The first expression tends to one as $k\to\infty$, since $n\to\infty$ forces $h_k\to\infty$ by finite Ramsey theory. Equation (6) therefore gives a strict gap even when *every* $H_k$ is a largest $K_k$-avoiding coloring. The classical lower bound on $R(k,k)$ supplies the exponential order in that case.

For the first assertion fix the finite graph. If $t$ points form a clique of a given color, the occupied classes form a clique of that color in the finite graph. With class occupancies $m_i$, the probability of success conditional on compatible labels is $2^{-\sum_i\binom{m_i}2}$. Since at most $h_k$ classes are occupied, the exponent is at least $(t^2/h_k-t)/2$. Conversely, prescribe evenly balanced occupancies on a largest clique of the graph. One particular such ordered label sequence has probability $n^{-t}$ and attains the same quadratic exponent up to $O_{h_k}(t)$. This proves the fixed-graph formula.

For the second assertion the Erdős–Szemerédi density theorem implies that every subset of size at least $\sqrt n$ has both color densities at most $q$ for some $q=q(a)<1$ and all sufficiently large $k$. Indeed, a sufficiently sparse color in any such set would force a homogeneous set of at least $(3/a)\log\sqrt n>k$ vertices. Increase $q$ if necessary so $-\log q<a/2$. [Erdős and Szemerédi, Theorem 2](https://doi.org/10.1007/BF02018669)

In any vertex set $S$ of size at most $nq^i$, order the vertices by repeatedly removing a vertex of minimum degree in the chosen color. While at least $\sqrt n$ vertices remain, each removed vertex has at most $q|S|$ forward neighbors of that color. Once fewer than $\sqrt n$ remain it has fewer than $\sqrt n\le nq^{i+1}$ forward neighbors for $i<k$. Assign each clique to its earliest vertex in this order and repeat on its forward neighbors, choosing a new order on each resulting set. At step $i$ there are at most $nq^i$ choices. Hence at most $n^j q^{e_j}$ unordered cliques of size $j$ occur in each color, for every $1\le j\le k$.

A tuple of $t\le k$ sampled labels with $j$ distinct classes induces a partition of its positions. There are at most $t^{2(t-j)}$ such partitions: specify the $t-j$ positions other than the first in each block, and give each one its block representative. For a fixed partition there are at most $2j!n^j q^{e_j}$ assignments capable of giving a monochromatic clique. Ignoring the extra internal fair-edge requirements gives
$$
 p_t(W_k)\le 2t!\,q^{e_t}
 \sum_{d=0}^{t-1}\left(\frac{t^2}{n q^t}\right)^d.
$$
Here $e_t-e_{t-d}\le td$. The ratio is exponentially small uniformly for $t\le k$. For every sequence $t\to\infty$ in that range, taking $e_t$-th roots gives the same upper bound $q+o(1)$, proving (6) at $t=k$. Thus the obstruction persists over a growing range of sizes in genuinely extremal finite colorings. The [fixed-graphon limit](GRAPHON_CLIQUE_LIMIT.md) can coexist with this gap.

For any fixed $C>0$, the same recursion works up to $t\le Ck$ after increasing $q=q(a,C)<1$ so that $-C\log q<a/2$. Thus along every subsequence with $t/k$ bounded and $t\to\infty$ the root stays bounded away from one. In the other direction the binomial Ramsey bound gives $n\le4^{h_k}\le4^k$, hence $h_k\ge ak/\log4$. For a balanced allocation of $t$ positions on a monochromatic clique of size $h_k$, the number of within-class pairs is at most $t^2/(2h_k)+h_k/2$ by rounding the equal occupancies to integers. Prescribing the labels costs $n^{-t}$. The logarithm of the normalized root is therefore at least $-O_a(k/t+1/k)$ for $t\ge k$. This proves (7), including its uniformity over the given hosts.

## The next term recovers the finite Ramsey order

At sample sizes $t/k\to\infty$, equation (7) gives a limiting root of one. The first-order correction still contains the order of the original graph. For any finite coloring $H$ of order $n$ with largest monochromatic clique size $h$, let $W_H$ use fair edges inside its $n$ equal classes as above. For $t\ge h$, put $B_h(t)=(\log 2)(t^2/h-t)/2$. Then
$$
 \frac{2^{-h/8}}{(t+1)^h}\left(\frac hn\right)^t e^{-B_h(t)}
 \ \le\ p_t(W_H)\ \le\
 2\binom nh\left(\frac hn\right)^t e^{-B_h(t)}. \tag{8}
$$
For the upper bound, labels compatible with one color occupy at most $h$ classes, and are therefore contained in some set of $h$ classes. Each such event has probability $(h/n)^t$. On compatible labels the probability of the required internal edges is at most $e^{-B_h(t)}$ by the sum of squared occupancies. Sum over the two colors. For the lower bound, require all labels to come from one fixed monochromatic $h$-clique. Conditional on this event, a particular balanced occupancy vector has probability at least $(t+1)^{-h}$. It maximizes the multinomial mass among the at most $(t+1)^h$ occupancy vectors. If $u$ is the fractional part of $t/h$, the sum of squared deviations from $t/h$ in this balanced vector is $hu(1-u)\le h/4$. Its internal edge cost is at most $B_h(t)+(h/8)\log 2$. This proves (8).

Define $m(k,t)$ as the minimum of $p_t(W_H)$ over both-color $K_k$-avoiding finite colorings $H$ which contain a monochromatic $K_{k-1}$. This definition does not require a largest witness as input. The family is finite up to isomorphism. Any largest witness belongs to it: adding a vertex joined to everyone in red creates a red $K_k$, so there was already a red $K_{k-1}$. Write $h=k-1$. For every $t\ge k$,
$$
 \frac{-\log m(k,t)-B_h(t)}{kt}
 =\frac{\log(M_k/h)}{k}
 + O\!\left(\frac{k}{t}+\frac{\log(t+1)}{t}\right). \tag{9}
$$
Indeed, the lower bound in (8) holds with $n$ replaced by $M_k$ for every eligible coloring. The upper bound in (8) can be evaluated on an $M_k$-vertex extremizer. Its overhead has logarithm at most $\log 2+h\log M_k=O(k^2)$ by the binomial Ramsey bound. Dividing by $kt$ gives (9). For $t=k^2$ the error in (9) is $O(1/k)$.

In particular, along **any** choice $t/k\to\infty$, the lower and upper limits of the left-hand side of (9) are exactly those of $k^{-1}\log R(k,k)$. To settle the original problem by this route one still needs an independent estimate of the minimum $m(k,t)$ at precision $o(kt)$ in its logarithm. The fixed-graphon convergence theorem supplies the quadratic term only.
