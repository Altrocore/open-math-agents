# Asymmetric checkpoint bounds through five times a low index

Let $r_k=R(k,k)^{1/k}$. Along any sequence of indices $m\to\infty$ with $r_m\to\sqrt2$, the following bounds hold.

| Range | Upper bound on $\displaystyle\limsup_m\max r_k$ in logarithms | Upper bound on the root, rounded up |
|---|---:|---:|
| $m\le k\le3m$ | 1.14469457 | 3.141482 |
| $m\le k\le4m$ | 1.20683859 | 3.342900 |
| $m\le k\le5m$ | 1.24344918 | 3.467554 |

The first two intervals are beyond the range of the [original mixed-clique recurrence calculation](DOUBLING.md). The last improves the logarithmic bound $1.2438$ in the [fivefold CD3 interval](cd3/NESTED.md). These results are conditional on the low sequence. If its successive terms are at most five times their predecessors eventually, the fivefold row also bounds the global limiting upper root.

## Stopping Pascal recursion on a square

Fix a threshold $q<t$. Expand the Pascal inequality $R(a,b)\le R(a-1,b)+R(a,b-1)$ from $(t,t)$ until entering the square $[1,q]^2$ or hitting an axis with the other threshold still above $q$. The path weight of a term is the number of legal decrement paths ending there. If the first entry is $(q,j)$ with $2\le j\le q$, take the last step in the first coordinate. No earlier point on such a path is in the square because its first coordinate is above $q$. There are $\binom{2t-q-j-1}{t-j}$ paths of this type. At the corner $(q,q)$, ending with a step in the second coordinate is counted as a separate orientation. On the axis $a=1$, the other coordinate $j$ runs from $q+1$ to $t$. The sum of its path weights is $\binom{2t-q-2}{t-q-1}$. The symmetric orientation contributes the same terms. Hence
$$
R(t,t)\le
2\binom{2t-q-2}{t-q-1}
+2\sum_{j=2}^q \binom{2t-q-j-1}{t-j}R(q,j).
$$

Lean verifies this exact binomial formula for the canonical diagonal Ramsey numbers used in Erdős #77. The proof establishes the Pascal inequality for the off-diagonal Ramsey table by partitioning the neighbors of a vertex by color. It also gives a finite bound for unequal starting thresholds. [Finite stopped-Pascal theorem](StoppedPascal.lean)

Take $D=160$, $u=\lceil m/D\rceil$ and $q=su$ for a grid index $D\le s\le300$. Use the mixed-clique and dependent-random-choice recurrences of [DOUBLING](DOUBLING.md) with grid spacing $u$, 96 density bins and 300 grid indices in each coordinate. Write $F_{s,j}$ for the resulting enclosure of $\limsup_m m^{-1}\log R(su,ju)$. The formulas in that proof use $u/m\to1/D$ and the density bin count. They apply to these grid parameters. The checker retains the smaller of $F_{s,j}$ and $F_{j,s}$ since the two orders are equal.

Put $a=s/D$. If a boundary threshold has $j_0/m\to x$ with $(j-1)/D<x\le j/D$, then monotonicity and the binomial bound supply the boundary exponent at most
$$
B(x)=\min\{F_{s,j},F_{j,s},H(a,x)\},\qquad
H(v,w)=(v+w)\log(v+w)-v\log v-w\log w .
$$
At a grid endpoint one may pass to a subsequence of terms in a fixed bin and use its limiting closed interval. This includes bin limits at zero. The number of terms in the stopped sum is $O(m)$. Consequently, at $t/m\to\tau>a$, its logarithm divided by $m$ is at most the maximum of the axis cost $H(\tau-a,\tau)$ and the boundary costs
$$
B(x)+H(\tau-a,\tau-x).
$$
The checker subdivides each boundary bin into 32 intervals. On each it evaluates the bound on $B$ at the upper endpoint and the path cost at the lower endpoint. Each evaluation and the final division by $\tau$ are rounded upwards using the interval arithmetic in the original checker.

## Uniform interval bound

For fixed $x$ and $B\le H(a,x)$, the function $(B+H(\tau-a,\tau-x))/\tau$ is nondecreasing for $\tau>a$. Its derivative has the sign of
$$
aH_1(\tau-a,\tau-x)+xH_2(\tau-a,\tau-x)-B,
$$
which is nonnegative by concavity and homogeneity of $H$. The axis term is the case $x=B=0$. The bin enclosure therefore only needs to be evaluated at the largest $\tau$ in the displayed range. The original comparison through $2m$ handles all smaller indices, including the interval before the stopping square. The selected square side indices for the three rows are respectively 289, 296 and 298. Taking a subsequence of maximizing thresholds and using the finite grid bounds verifies uniformity even when the maximizing threshold varies with $m$.

## Replay

The checker uses the same recurrence and interval arithmetic as the doubling calculation. Its grid has 160 steps per unit and 300 indices per axis. This command also checks the [bounds between two low indices](CHECKPOINT_GAPS.md).

~~~sh
build=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra verify_checkpoint_envelope.cpp -o "$build/check"
nice -n 15 "$build/check"
~~~

[Integer replay](verify_checkpoint_envelope.cpp)
