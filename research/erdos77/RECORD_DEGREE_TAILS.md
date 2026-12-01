# Degree spread in Ramsey colorings at growth records

Write $M_k=R(k,k)-1$ and $a=\limsup_k k^{-1}\log M_k$. Take tilted record indices $k$ and slopes $a_k\to a$ for which
$$
 M_{k-t}\le M_k e^{-a_k t}\qquad (0\le t\le k-2).
$$
For any extremal host on $n=M_k$ vertices let $d(v)=|N_R(v)|/n$. For two disjoint nonempty sets $S,T$ put
$$
 \Delta(S,T)=\frac1{|S|}\sum_{u\in S}d(u)-\frac1{|T|}\sum_{v\in T}d(v).
$$
There is a constant $c_a>0$ such that for every fixed $0<\eta<1/2$,
$$
 \Delta(S,T)\le e^{-a}-c_a\min(|S|,|T|)/n+o(1)
 \quad\text{uniformly for }|S|,|T|\ge\eta n.
 \tag{1}
$$
In particular, the interval containing all but the lowest and highest $\lfloor\eta n\rfloor$ red degrees has normalized width at most $e^{-a}-c_a\eta+o(1)$. The individual degree range bound is $M_{k-1}/n+1/n\le e^{-a}+o(1)$, obtained by intersecting the red neighborhood of a maximum-degree root with the blue neighborhood of a minimum-degree root. The extra saving in (1) comes from induced density on the two degree tails. [Tilted indices and the mixed-neighborhood estimate](RECORD_NEIGHBORHOODS.md)

## Mixed neighborhoods of large sets

The Erdős–Szemerédi density theorem gives $d_a>0$ such that every induced subset of order at least $e^{ak/2}$ in a $K_k$-avoider has density at least $d_a$ in both colors, for all sufficiently large $k$. Indeed, take the density cutoff small enough that the theorem forces a monochromatic clique of order $k$ at $\log |U|\ge ak/2$. This applies to every fixed positive fraction of $n$ along the records. [Erdős and Szemerédi, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf)

For a uniform target $z$ define
$$
 p(z)=\frac{|N_R(z)\cap S|}{|S|},\qquad q(z)=\frac{|N_B(z)\cap T|}{|T|}.
$$
We have $\mathbb E(p+q-1)=\Delta(S,T)-1/n$. To control the other term in $pq=p+q-1+(1-p)(1-q)$, put $d_0=d_a/8$. Suppose the red density between $S$ and $T$ is at least $1/2$. The average of $1-q$ on $S$ is then at least $1/2$. Fewer than $|S|/4$ vertices of $S$ have internal blue degree below $d_0|S|$. Otherwise the induced graph on those vertices would have blue density at most $d_0|S|/(|S|/4-1)<d_a$, since each internal blue degree there is still below $d_0|S|$. On the rest of $S$, $1-p\ge d_0$, and removing the exceptional vertices reduces the sum of $1-q$ by at most $|S|/4$. This gives a contribution at least $d_0|S|/(4n)$ to $\mathbb E[(1-p)(1-q)]$. If the blue cross density is at least $1/2$, the symmetric argument on $T$ gives $d_0|T|/(4n)$. Thus with $c_a=d_a/32$,
$$
 \mathbb E(pq)\ge \Delta(S,T)+c_a\min(|S|,|T|)/n-1/n.
 \tag{2}
$$

If $\mathbb E(pq)>e^{-a}+\varepsilon$ for some fixed $\varepsilon>0$, a fixed positive fraction has $pq\ge e^{-a}+\varepsilon/2$. Divide the two coordinates into a fixed grid of mesh smaller than $\varepsilon/8$. One cell contains a linear-size target set $B$ and has lower endpoints $p_0,q_0$ satisfying $p_0q_0>e^{-a}$. Choose $d<p_0$, $f<q_0$ with $df>e^{-a}$. The mixed dependent-random-choice lemma yields
$$
 M_{k-t}\ge |B|(df)^t
$$
for each fixed $t$ and all sufficiently large $k$. Its hypotheses hold for the two linear-size source sets because $R(t,k)$ is polynomial in $k$ at fixed $t$. The finite choice of grid cells makes the constants uniform. Taking a fixed $t$ large enough violates the record inequality. Hence $\mathbb E(pq)\le e^{-a}+o(1)$ uniformly for the sets in (1), proving the result by (2). Apply (1) to the largest and smallest $\lfloor\eta n\rfloor$ degrees for the trimmed interval.

The same calculation gives a finite-scale implication without the record hypothesis. In any sequence of $K_k$-avoiders with $n\ge e^{ak}$, fix $\eta>0$, take disjoint $S,T$ of size at least $\eta n$, and assume $\Delta(S,T)\ge0$. Put $D=\Delta(S,T)+c_a\min(|S|,|T|)/n$. For every fixed $0<\varepsilon<c_a\eta/2$ there are constants $\gamma,\tau>0$, depending only on $a,\eta,\varepsilon$, such that
$$
 M_{k-t}\ge\gamma n(D-\varepsilon)^t
 \qquad(1\le t\le\tau k)
 \tag{3}
$$
for all sufficiently large $k$. Indeed (2) and $0\le pq\le1$ give a positive fraction of targets with $pq\ge D-\varepsilon/3$. A grid of sufficiently small fixed mesh and a further fixed decrease of both coordinates give $df\ge D-\varepsilon$ on one cell containing a positive fraction. There are finitely many choices of the endpoints and all selected endpoints are bounded away from zero. In each one-color dependent-random-choice application the available exponent in the size condition is therefore positive and uniform. The Pascal bound $\log R(t,k)\le t\log(e(1+k/t))$ verifies both size conditions for all $t\le\tau k$ by making $\tau>0$ sufficiently small. Equation (3) compares actual Ramsey orders under the stated degree-spread hypothesis.

## A bound for graphon degree ranges

Let $W$ be a cut limit of extremizers at the same records. Put $c=e^{-a}$, and write $U(z)$ and $l(z)$ for the essential supremum and infimum of its $z$-th column. The mixed neighborhood condition gives $U(z)(1-l(z))\le c$ almost everywhere. Let $H=\operatorname{ess\,sup}W$ and $L=\operatorname{ess\,inf}W$. For every $\varepsilon>0$ there are positive-measure sets of columns with $U>H-\varepsilon$ and with $l<L+\varepsilon$. By symmetry almost every value $w$ across the two sets satisfies
$$
 (H-\varepsilon)(1-w)\le c,\qquad w(1-L-\varepsilon)\le c.
$$
Letting $\varepsilon$ decrease to zero gives $H(1-L)\le c(H+1-L)$. In particular, either $H\le2c$ or $L\ge1-2c$.

Suppose $a>\log2$ so that $c<1/2$. In the case $H\le2c$, for almost every $x,y,z$,
$$
 W(x,z)-W(y,z)\le c-(1-2c)W(y,z).
$$
This follows from $W(x,z)(1-W(y,z))\le c$. Write $P=\int W$, $p_*=\min(P,1-P)$, and let $d_{\min},d_{\max}$ be the essential extrema of $d_W(x)=\int W(x,z)\,dz$. Integrating and averaging over $x$ gives $d_{\min}\ge (P-c)_+/(2c)$; taking the degree spread in the same inequality gives $d_{\max}-d_{\min}\le c-(1-2c)d_{\min}$. Apply the complementary argument if $L\ge1-2c$. In both cases,
$$
 d_{\max}-d_{\min}\le c-\frac{1-2c}{2c}(p_*-c)_+ .
 \tag{4}
$$
The degree spread here is the essential range of a limit, so individual exceptional finite vertices can disappear. Equation (1) gives a strict quantitative saving at every fixed finite quantile without requiring an edge-density hypothesis. In the additional regime $n\ge e^{1.2472k}$, the certified large-set density bound already forces a much narrower degree range after removing $O(e^{1.247176644896k})$ exceptional vertices. [Conditional numerical refinement](RECORD_SAMPLING.md)

The conclusions hold for every extremizer at the specified records, including colorings with uniform top-clique marginals. Convergence of the diagonal roots remains open.
