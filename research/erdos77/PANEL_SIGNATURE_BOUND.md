# A sharper bound for opposite-color panel signatures

Let $M_t=R(t,t)-1$ and let $\delta_k(n)$ denote the probability that flipping a uniform edge of a uniform labeled coloring of $K_n$ with no monochromatic $K_k$ creates a monochromatic $K_k$. For $1\le s\le k-2$, put $D_s=R(s,k)-1$. If $R(s,k)\le m<n\le M_k$, then
$$
M_{k-s}\ \ge\ (n-m)\left[2^{-s}-\frac{2(1-2^{-s})m}{m-D_s}\,\delta_k(n)\right]_+ .
\tag{1}
$$

The analogous [one-vertex estimate](PIVOTAL_TRANSFER.md) controls growth from the preceding threshold. For a panel of several vertices it suffices to estimate the probability of one specified signature. The red and blue cliques can be selected from the full panel because their tests use different completions.

## The probability of a specified cube point

Let $\mu$ be a probability distribution on the $s$-cube, and fix a point $a$. Write $x^i$ for $x$ with coordinate $i$ flipped. Then
$$
[2^{-s}-\mu(a)]_+\ \le\ \frac{1-2^{-s}}{s}
\sum_{i=1}^{s}\sum_{x:x_i=0}|\mu(x)-\mu(x^i)| .
\tag{2}
$$

Choose a uniform cube point $W$, and move from $a$ to $W$ by flipping the differing coordinates in uniform random order. By symmetry, all edges from distance $j$ to distance $j+1$ from $a$ have the same probability of being traversed. That probability is
$$
\frac{\Pr(d(a,W)>j)}{\binom{s}{j}(s-j)}\ \le\ \frac{1-2^{-s}}{s},
$$
because the numerator is at most $\Pr(W\ne a)$ and the denominator is $s\binom{s-1}{j}$. Telescoping $\mu(W)-\mu(a)$ along the path and taking expectations gives (2). Its constant is sharp. For the uniform law on the cube with $a$ deleted, the deficit is $2^{-s}$ and the edge sum is $s/(2^s-1)$.

Now suppose $\mu$ is the projection of a uniform law on a nonempty family $\mathcal F$ of a larger cube, with $i$ a tracked coordinate. For a projected edge $\{x,x^i\}$, match completions by flipping $i$. The difference in the sizes of the two fibers is bounded by the number of unmatched completions. Each unmatched completion has its $i$-flip outside $\mathcal F$. Summing over the projected edges and dividing by $|\mathcal F|$ gives
$$
\sum_{x:x_i=0}|\mu(x)-\mu(x^i)|\ \le\ \Pr_{Z\in\mathcal F}(Z^i\notin\mathcal F),
$$
where $Z$ is uniform. The same deleted-point example attains (2) after this substitution.

## Applying the bound to the panel

Choose a uniform $m$-set $P$ independently of the coloring and condition on the induced colorings on $P$ and its exterior. In $P$, pack disjoint red $s$-cliques greedily until at most $D_s$ vertices remain. The absence of a blue $K_k$ guarantees a red $s$-clique whenever at least $R(s,k)$ vertices remain. Pack blue $s$-cliques separately in the full panel by the color-reversed rule. Use deterministic tie-breaking and choose one clique uniformly from each packing. For each color, a given vertex has probability at most $s/(m-D_s)$ of being selected. The two selected cliques may share vertices. Condition also on this selection, which depends only on the panel coloring and the selection randomness.

Couple two uniform valid completions of the cut between $P$ and its exterior. Reveal one exterior column in each completion at a time, in a fixed order. Given the respective histories, project the first column law onto the $s$ bits at the red roots and the second onto the $s$ bits at the blue roots. Write $p$ for the first law's probability of the all-red tuple and $q$ for the second law's probability of the all-blue tuple. Couple the two target events by a common uniform random variable, so both occur with probability $\min(p,q)$. Sample the tuples conditional on these events and fill the remaining column entries from their conditional laws. This constructs valid marginal completion laws. In particular,
$$
\min(p,q)\ \ge\ 2^{-s}-[2^{-s}-p]_+-[2^{-s}-q]_+.
$$
For each marginal, the unrevealed cut bits are uniform on the family of valid completions compatible with its revealed history. Flipping a tracked bit stays in that fiber exactly when it preserves validity, because the bit was unrevealed. Thus each deficit is bounded by (2) with the edge sum replaced by the sum of conditional pivotal probabilities over its roots.

The exterior vertices meeting both tests have no red or blue $K_{k-s}$ in their common induced coloring. Such a red clique would extend with the red roots in the first completion, and a blue clique would extend with the blue roots in the second. Consequently at most $M_{k-s}$ exterior vertices meet both tests in any realization.

On averaging over histories in a fixed marginal, the conditional pivotal probabilities recover those under the uniform valid cut law. This marginal law is independent of the root choices given the two induced colorings. Averaging over roots therefore bounds each marginal's expected sum by $s/(m-D_s)$ times the expected pivotal mass on the cut. Averaging over $P$ gives total expected cut pivotal mass $m(n-m)\delta_k(n)$. Each edge is equally likely to cross the independently sampled panel, and the cut always has $m(n-m)$ edges. The two marginal contributions, each multiplied by $(1-2^{-s})/s$ from (2), prove (1).

The conditional success probability uses the maximum of the two positive deficits as its possible loss from $2^{-s}$. The proof bounds that maximum by their sum. Color symmetry can equate marginal averages when the selections are symmetric, but equality of the averages alone gives no bound on how often both deficits occur together.

## Growing panels

If $R(s,k)=o(n)$, choose $m=o(n)$ with $R(s,k)=o(m)$. Then (1) gives
$$
n\le(1+o(1))\,2^sM_{k-s}
\qquad\text{if}\qquad 2^s\delta_k(n)=o(1).
$$
For example, if $n\ge e^{ak}$ for fixed $a>0$ and $\delta_k(n)=o(1/k)$, this applies throughout $1\le s\le\lfloor\log_2 k\rfloor$. In this range $R(s,k)\le\binom{s+k-2}{s-1}=e^{o(k)}$ and $2^s\le k$.
