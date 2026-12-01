# The Spencer lower-bound construction with prescribed edges

Fix an integer $r\ge2$ and $\eta>0$. For every fixed $0<c<\sqrt2/e$, set $n=\lfloor c k2^{k/2}\rfloor$. For all sufficiently large $k$, any partial red–blue coloring on $n$ vertices extends to a coloring with no monochromatic $K_k$, provided the graph of prescribed edges of **each** color is $K_{r+1}$-free and has maximum degree at most $n^{1/r-\eta}$. The same assertion holds at the near-endpoint order
$$
n=\left\lfloor\frac{\sqrt2}{e}k2^{k/2}\exp\!\left(-\frac{(3/2)\ln k+2}{k}\right)\right\rfloor
$$
In particular, the allowed host orders approach the Spencer leading constant. The prescribed edges need no compatibility condition beyond being a partial coloring and satisfying the stated two graph bounds. [Spencer, *Ramsey's theorem—A new lower bound*](https://www.cs.umd.edu/~gasarch/COURSES/752/S25/slides/spencerLBR.pdf)

## A rooted bound on the prescribed edges

Consider one of the prescribed-color graphs $F$, with maximum degree $\Delta$. Fix an unassigned pair of vertices $x,y$, and take a uniform $k$-set $S$ containing both. The aim is a uniform bound on $\mathbb E\,2^{e(F[S])}$. Sample the remaining $k-2$ vertices in order, without replacement, and use positions 1 and 2 for $x,y$. Put
$$
\lambda=k-\#\{\text{components of }F[S]\},\qquad D=\frac{\Delta}{n-k},
$$
where isolated vertices are counted as components and $n>k$. A spanning forest of $F[S]$ has $\lambda$ edges.

If $\lambda=0$, there are no edges. If $\lambda=1$, there is exactly one edge and at least one endpoint is unanchored, since $xy$ is unassigned. A union bound over its possible positions gives $\Pr(\lambda=1)\le k^2D$. This uses the fact that on exposing an unanchored vertex after a prescribed neighbor, it is uniform over at least $n-k$ unused vertices, at most $\Delta$ of which are neighbors.

For $\lambda=l\ge2$, retain $l-1$ edges of a spanning forest so that the two anchors are in different components. If they start in one component, delete an edge on their path; if they start in different components, delete any forest edge. For each resulting forest on positions, root every anchored component at its anchor and every other component arbitrarily. Expose roots first, then each remaining position after its parent. The probability that all $l-1$ demanded edges are present is at most $D^{l-1}$, by the same conditional probability bound at each step. The order of exposure may depend on the candidate forest, which is fixed before sampling. There are at most $k^{2(l-1)}$ candidate forests. Thus
$$
\Pr(\lambda=l)\le (k^2 D)^{l-1}.
$$

Let the nontrivial components have sizes $l_1+1,\ldots,l_j+1$, so $\sum_i l_i=l$. Turán's bound and $K_{r+1}$-freeness imply
$$
e(F[S])\le \frac{1-1/r}{2}\sum_i(l_i+1)^2
\le \frac{1-1/r}{2}(l+1)^2.
$$
The second inequality follows by repeatedly combining positive integers $v,w$, using $(v+1)^2+(w+1)^2\le(v+w+1)^2$. Therefore
$$
\mathbb E\,2^{e(F[S])}
\le 1+2k^2D+
\sum_{l=2}^{k-1}(k^2D)^{l-1}2^{(1-1/r)(l+1)^2/2}.              \tag{1}
$$
This is a finite estimate for every unassigned anchor pair.

For $2\le l\le k-1$, the identity $(l+1)^2/(l-1)=l+3+4/(l-1)$ bounds the ratio by $k+6$. At either order in the theorem,
$$
\ln n=\frac{k}{2}\ln 2+O(\ln k),\qquad
k^2D\le \exp\!\big[-(1-1/r+\eta)(k/2)\ln 2+O(\ln k)\big].
$$
Each term of the sum in (1) is thus at most $e^{-\gamma k(l-1)}$ for a fixed $\gamma>0$ and all sufficiently large $k$. It follows that $\mathbb E\,2^{e(F[S])}\le1+o(1)$, uniformly over the prescription, the color, and the unassigned anchor pair.

## Local-lemma criterion for weighted rooted probabilities

Independently color every unassigned edge fairly. Index a bad event by a color and a $k$-set. A set containing a prescribed edge of the opposite color contributes no event of the target color. A remaining event $E$ requires a nonempty set $U_E$ of unassigned edge variables to have the target color, and has probability $p_E=2^{-|U_E|}$. For $k>r$, a monochromatic event cannot already be fully prescribed, by $K_{r+1}$-freeness in each color.

For each unassigned edge $f$, let $W(f)=\sum_{E:f\in U_E}p_E$. Join events in the dependency graph if they share an unassigned variable. Their nonneighbor families depend on disjoint variables from the event in question. For each event $E$, the sum of probabilities of neighbors is at most $\sum_{f\in U_E} W(f)$. This can overcount neighbors and may include $E$ itself, both of which are harmless for the upper bound.

A finite sufficient condition is $p_E<1/2$ for every event and $\sum_{f\in U_E}W(f)\le1/4$ for every event. Set $x_E=2p_E$. Then
$$
\prod_{E'\sim E}(1-x_{E'})\ge1-\sum_{E'\sim E}x_{E'}\ge1/2.
$$
The asymmetric Lovász local lemma gives positive probability of avoiding all events. More generally, for any $\theta>1$, put $p_*=\max_E p_E$ when there is an event. The same proof works with $x_E=\theta p_E$ whenever $\theta p_*<1$ and each neighboring probability sum is at most $(1-\theta p_*)\ln(\theta)/\theta$. Indeed $\ln(1-x)\ge-x/(1-\theta p_*)$ for $0\le x\le\theta p_*$. Thus if $p_*=o(1)$, a fixed upper bound strictly below $1/e$ on those sums suffices by taking $\theta=e$. This criterion makes no assumption of identical bad-event probabilities. If there are no possible events, every completion works.

## Applying the criterion

At an unassigned edge $f$, the total probability of events of a specified color incident to $f$ is at most
$$
\binom{n-2}{k-2}2^{-\binom{k}{2}}\,\mathbb E\,2^{e(F[S])},
$$
where $S$ is anchored at its endpoints and $F$ is the prescribed graph of the specified color. For a compatible support the event probability is exactly $2^{-\binom{k}{2}+e(F[S])}$. Incompatible supports were omitted, so including their positive weight yields an upper bound. Summing over the two colors and using (1) bounds $\max_f W(f)$ by $2(1+o(1))\binom{n-2}{k-2}2^{-\binom{k}{2}}$.

Write $n=\lfloor c_k k2^{k/2}\rfloor$. At both orders considered, $c_k$ is bounded above and away from zero, and Stirling's bound gives
$$
k^2\binom{n-2}{k-2}2^{-\binom{k}{2}}
=O\!\left(k^{3/2}\left(\frac{c_k e}{\sqrt2}\right)^k\right).
$$
For instance, use $\binom{n-2}{k-2}=\binom nk\,k(k-1)/(n(n-1))$ and $\binom nk\le n^k/k!$. For the fixed $c_k=c<\sqrt2/e$ this tends to zero. At the stated near-endpoint order, the asymptotic form of Stirling's formula gives
$$
k^2\binom{n-2}{k-2}2^{-\binom{k}{2}}\longrightarrow
\frac{1}{2\sqrt{2\pi}}<\frac14.
$$
Indeed, the prefactor before $k^{3/2}(c_ke/\sqrt2)^k$ is asymptotic to $1/(c_k^2\sqrt{2\pi})$, and $k^{3/2}(c_k e/\sqrt2)^k=e^{-2}$. Here the replacement of $\binom nk$ by $n^k/k!$ incurs a factor tending to one since $k^2/n\to0$. The floor in $n$ also only changes this factor by $1+o(1)$.

An event uses at most $\binom{k}{2}$ variables, so its sum of neighboring probabilities is at most $(1+o(1))k^2\binom{n-2}{k-2}2^{-\binom{k}{2}}$. A nonempty support also gives $p_E\le W(f)$ for any variable $f$ it uses, so all $p_E=o(1)$. The finite local-lemma criterion applies at either host order and proves the extension theorem.
