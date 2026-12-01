# A narrow interval for random prefixes of finite Ramsey witnesses

Write $R(h)=R(h,h)$. Assume the analytic CD3 bank theorem and its checked profiles. Let $G$ be any red-blue coloring of $n\ge\exp(1.24721613h)$ vertices with no monochromatic $K_h$. For any $T(h)\to\infty$, with probability tending to one a **single uniform ordering** satisfies both assertions in all three rows simultaneously, for every integer $T(h)\le t\le h/m$ in the respective row.

* The first $\lfloor b_-^t\rfloor$ vertices contain no monochromatic $K_t$.
* The first $\lfloor b_+^t\rfloor$ vertices contain both a red $K_t$ and a blue $K_t$.

| $m$ | Avoidance base $b_-$ | Occurrence base $b_+$ | Profile |
| ---: | ---: | ---: | ---: |
| 400 | 1.405 | 1.53 | 196 |
| 650 | 1.407 | 1.51 | 345 |
| 592000 | 1.4142008 | 1.41434 | 475 |

For $h/1000\le t\le h/400$, the 1000-fold schedule raises the avoidance base in the first row to $1.4142136$. Its expected number of forbidden cliques across the full schedule tends to zero, so its ordering property and the two-color occurrence assertion hold simultaneously with high probability.

The bounds are uniform over the specified hosts. Each interval contains $\sqrt2=1.41421356\ldots$. The host threshold has exponent $0.000000004592$ below the combined diagonal bound. The existence of arbitrarily large hosts at this height is open. The earlier independent-edge comparison samples only $O(h)$ vertices. Here the prefix can contain exponentially many vertices in $h$, and the host can change with $h$. The transfer at $h/1000\le t\le h$ applies at larger clique sizes. [Earlier coupling](RECORD_SAMPLING.md) · [1000-fold transfer](cd3/NESTED.md) · [Bank premise](cd3/README.md)

## Hereditary edge densities

For each row use the nested profile with the stated zero-based index. Its density threshold $p$ and its exponent $z$ at ratio one are displayed below. The constants $l,u,\varepsilon,\beta$ are used in the proof.

| Profile | $p$ | $z$ | $l$ | $u$ | $\varepsilon$ | $\beta$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 196 | 0.506249001 | 1.243067056982 | 0.4812 | 0.5188 | 0.12 | 1.45 |
| 345 | 0.504999001 | 1.244515301922 | 0.48499 | 0.51501 | 0.1 | 1.44 |
| 475 | 0.500009001 | 1.247213786907 | 0.4999729 | 0.5000271 | 0.00016 | 1.414254 |

Write $a=1.24721613$. There is a constant $C$ for which every induced set of size at least $E=\lceil C e^{zh}\rceil+1$ has each color density between $1-p$ and $p$. Indeed, applying the profile to the denser set in that color would force a monochromatic $K_h$. If $S$ has size much greater than $E$, fewer than $2E$ vertices have degree into $S$ in a specified color outside $[l|S|,u|S|]$.

For the last assertion, sets $X,Y$ of the same size $s\ge E$ and disjoint have cross density in $[1/2-3(p-1/2),1/2+3(p-1/2)]$, by subtracting their two internal counts from the count in $X\cup Y$. If $E$ vertices violate the upper degree bound, use them as $X$ and take $Y$ uniformly of size $E$ in $S\setminus X$. The expected cross density exceeds the allowed upper bound, because removing $X$ changes the normalized degrees by $O(E/|S|)$ and $u>1/2+3(p-1/2)$. The lower degree bound follows from the lower discrepancy inequality. Its strict slack absorbs the missing self-edge. [Profile data](cd3/nested.json) · [Discrepancy derivation](RECORD_SAMPLING.md#from-large-set-densities-to-signature-splits)

## Counting and spreading cliques

Fix either color. Put $k=\lceil t/(1-\varepsilon)\rceil$ using the parameters of the row. The numerical margin
$$
 \frac{\log(2/l)}{m(1-\varepsilon)}<a-z
$$
ensures $n l^k/(2^k E)$ grows exponentially in $h$ uniformly throughout the range.

Let $\mathcal F$ consist of the $k$-cliques of the chosen color such that for each subset of $i$ of their vertices, its common neighborhood in that color has size in $[nl^i,nu^i]$. The common neighborhood of the empty set is the whole host. To grow one of these cliques, after choosing $i$ vertices select the next vertex in their common neighborhood. Require it to split the common neighborhood of *every* subset of the $i$ vertices with a fraction of neighbors between $l$ and $u$. Each of the at most $2^i$ sets is large enough for the degree estimate. At most $2^{i+1}E$ choices are excluded. The current common neighborhood has at least $nl^i$ vertices, so at least $nl^i/2$ choices remain. They produce exactly the required bounds on every newly formed subset's common neighborhood. This gives, with $e_i=\binom i2$,
$$
 |\mathcal F|\ge \frac{(n/2)^k l^{e_k}}{k!}.
$$

Let $\mathcal F_J$ denote the members containing a fixed set $J$ of $j$ vertices. For any partially specified extension of $J$ contained in at least one member of $\mathcal F$, its common neighborhood has at most $nu^i$ vertices when the partial extension has size $i$. Counting the remaining vertices in order and dividing by $(k-j)!$ therefore gives
$$
 |\mathcal F_J|\le \frac{n^{k-j}u^{e_k-e_j}}{(k-j)!}.
$$

Set $R=n/\beta^k$ and choose $J$ maximizing $|\mathcal F_J|R^{|J|}$, including the empty set as a candidate. The preceding two bounds and $k!/(k-j)!\le k^j$ imply, for $v=j/k$,
$$
 v\log\beta-\frac{v^2}{2}\log(1/u)\le\frac12\log(u/l)+O(\log k/k).
$$
On $[\varepsilon,1]$ the left side is concave, and its two endpoint values exceed $\log(u/l)/2$ strictly. Thus $j<\varepsilon k$ for all sufficiently large $t$. Remove $J$ from each member containing it. Each residual set spans a clique on more than $(1-\varepsilon)k\ge t$ vertices. For a uniform residual set $D$ and any fixed $s$-set $B$ disjoint from $J$, maximality at $J$ gives
$$
 \Pr[B\subseteq D]=|\mathcal F_{J\cup B}|/|\mathcal F_J|\le R^{-s}.
$$
The removed vertices need never appear in the random prefix.

## Sampling a uniform prefix

Let $M=\lfloor b_+^t\rfloor$. Select vertices independently with probability $q=M/(2n)$. Normalize the number of contained residual sets by its mean. For two such sets, the normalized joint inclusion probability is $q^{-s}$ if they overlap in $s$ vertices. Conditional on the first set, an overlap of size $s$ has probability at most $\binom ks R^{-s}$. Consequently the relative variance is at most $(1+1/(qR))^k-1$. Since
$$
 \log b_+>\frac{\log\beta}{1-\varepsilon},
$$
$qR$ grows exponentially in $t$ and the variance is $\exp[-\Omega(t)]$. Chebyshev's inequality implies that the sample contains a clique with this same bound on failure probability. Couple the sample to the first positions of a uniform permutation by first drawing its binomial size. Its probability of exceeding $M$ is $\exp[-\Omega(M)]$, so the uniform $M$-prefix contains a clique with the asserted probability. Apply the argument in each color.

For the smaller prefix, the hereditary upper density $p$ bounds the number of $t$-cliques in either color by $n^t p^{e_t}$. In a candidate vertex set, successively remove a vertex of minimum degree and charge each clique to its first removed vertex. At depth $i$ the candidate set has at most $n p^i$ vertices. While more than $np^{i+1}$ remain, this remaining set has size at least $E$ and its minimum degree is at most $p$ times its order. Once fewer remain, the desired forward-degree bound is automatic, including equality at the boundary. Induction gives the count because $np^t\gg E$ in the given range. With $m'=\lfloor b_-^t\rfloor$, the expected number of monochromatic $t$-cliques in the first $m'$ positions is at most $2(m')^t p^{e_t}=\exp[-\Omega(t^2)]$, using $(b_-)^2p<1$.

Sum the two failure estimates over $t\ge T(h)$. The resulting geometric tails tend to zero and require no independence between prefix lengths. The height and logarithmic inequalities in this proof have an exact rational replay. [Numerical checks](verify_finite_sampling_window.py)

The larger prefix in fact contains exponentially many *vertex-disjoint* $K_t$'s in each color. Fix any $0<c<\log b_+-(\log\beta)/(1-\varepsilon)$ and choose $b_0$ strictly between $\beta^{1/(1-\varepsilon)}$ and $b_+e^{-c}$. Split the larger prefix into consecutive disjoint blocks of $\lfloor b_0^t\rfloor$ vertices, ignoring its remainder. Each block is a uniform subset of the host. The proof at base $b_0$ gives probability $\exp[-\Omega(t)]$ that a block misses a clique in either color. The expected fraction of such blocks has the same bound. By Markov's inequality at least half the blocks contain both colors except with probability $\exp[-\Omega(t)]$. There are more than $2e^{ct}$ blocks eventually. Taking one clique of each specified color per successful block gives the claim, simultaneously over the same range of $t$ by summation.
