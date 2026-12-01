# Almost every valid seed at Spencer's scale extends through all later levels

Let $N_t=\lfloor(\sqrt2/e)t2^{t/2}\exp(-5\ln(t)/t)\rfloor$. Choose a uniformly random labeled coloring $H$ of $[N_k]$ with no monochromatic $K_k$. With probability tending to one as $k\to\infty$, **every edge of $H$ can be preserved in a single coloring of the positive integers** in which $[N_t]$ has no monochromatic $K_t$ for every $t\ge k$.

At just the next level the direction of sampling makes a measurable difference. Almost every valid seed extends intact, although a uniform valid coloring at $N_{k+1}$ has doubly exponentially small probability of containing *any* valid $N_k$-vertex seed. This gives a typical starting point for the infinite construction. The orders are explicit lower bounds for the Ramsey numbers. [Reverse sampling theorem and definitions](CONSECUTIVE_RESTRICTIONS.md) · [Earlier infinite construction](NESTED_RAMSEY_WITNESSES.md)

## Loads through unassigned edges

Write $m=N_k$, $p_t=2^{-\binom t2}$, and let the future edges, those with an endpoint outside $[m]$, be initially independent and fair. For $t>k$ and a future pair $e\subset[N_t]$, let $T_e(t)$ be the sum, over all $t$-sets containing $e$ and both colors, of the conditional probabilities of the indicated monochromatic cliques given $H$. Set
$$
 w_t=2\binom{N_t-2}{t-2}p_t=O(t^{-11/2}).
$$
The bound follows from Stirling as in the reverse sampling theorem. Within each level all fresh–fresh pairs have the same load by permutation of the fresh vertices. For mixed pairs the load depends only on the planted endpoint $v$. We first bound the loads before imposing any other prefix constraints.

If a tested clique has $r$ planted vertices, its conditional probability is the indicator that its planted edges have the specified color times $2^{-\binom t2+\binom r2}$. Terms with $r\ge k$ vanish in a valid seed. For sums of products of the other terms we compare expectations to an unconditioned fair seed. A product involving at most $q=k$ terms specifies at most $q\binom k2$ planted edges. Through each planted edge, the sum of the local-lemma weights of forbidden red and blue seed cliques is $O(k^{-11/2})$. The conditional local lemma therefore increases the expectation of each product by at most $\exp(O(qk^2k^{-11/2}))=1+o(1)$, uniformly in the level and the specified supports. An inconsistent prescription has zero mass under both laws. These estimates use the elementary conditional local lemma described in the [reverse sampling proof](CONSECUTIVE_RESTRICTIONS.md).

In particular $\mathbb E T_e(t)\le(1+o(1))w_t$. For the one fresh–fresh load at each level, Markov's inequality and $\sum_{t>k}t^{-2}=o(1)$ give $T_e(t)\le t^2w_t$ simultaneously with high probability. It remains to control all $m$ different mixed loads.

## Mixed pairs with at most $0.99t$ planted vertices

Fix a mixed pair and let $X$ denote the part of its load with $r\le\min(0.99t,k-1)$. Under the fair seed expand the $q$th moment into nonnegative terms. After any $q-1$ factors, the union of the specified planted supports has at most $qk$ vertices and includes the common planted endpoint $v$ whenever there were preceding factors. A uniform next $t$-set through the pair has probability at most $(Cqkt/N_t)^i$ of including at least $i$ further vertices of this union. This follows by a union bound over $i$ vertices sampled without replacement.

If exactly $i$ further vertices are shared then at most $\binom{i+1}2$ planted edges in the next factor have already been specified. Only these edges can increase its expectation, by a factor at most $2^{\binom{i+1}2}$. The weights for future edges remain separate in the moment expansion, even when two potential cliques share a future edge. Relative to the unrestricted single-factor fair sum $w_t$, the conditional sum over this next factor is at most
$$
 1+\sum_{1\le i\le0.99t}(Cqkt/N_t)^i2^{\binom{i+1}2}
 \le 1+e^{-c t}
$$
for an absolute $c>0$ and all large $k$. Indeed $N_t\asymp t2^{t/2}$, and $qk=k^2\le t^2$. Iteration and the comparison of planted laws yield $\mathbb E_H X^q\le(1+o(1))w_t^q$. Thus the probability that any planted vertex at any future level has $X>t^2w_t$ is at most $(1+o(1))m\sum_{t>k}t^{-2k}=o(1)$.

## Mixed pairs with more than $0.99t$ planted vertices

This part $Y$ is possible only for $k<t<k/0.99$. For each $0.99t<r\le k-1$ and specified color its contribution is a nonnegative deterministic coefficient times the number $C_{r,v}$ of corresponding monochromatic $r$-sets through $v$ in the planted seed. For a fair seed put $a_r=\mathbb E C_{r,v}=\binom{m-1}{r-1}p_r$. Uniformly in this range,
$$
 \mathbb E C_{r,v}^2\le(1+o(1))a_r^2.                       \tag{1}
$$
To check (1), choose two random $r$-sets through $v$ and let $s$ be their intersection size. The ratio on the left to $a_r^2$ equals the average of $2^{\binom s2}$. The term $s=1$ is at most one. For $2\le s\le r/2$, the intersection probability is at most $(Cr^2/m)^{s-1}$ and $\binom s2\le (s-1)r/4$, so this part is $o(1)$. For $s>r/2$ write $d=r-s$. Its term is
$$
 a_r^{-1}\binom{r-1}d\binom{m-r}d 2^{-\binom r2+\binom{r-d}2}.
$$
These terms total at most $a_r^{-1}\sum_{d\ge0}(rm2^{-3r/4+1/2})^d=o(1)$. The ratio in the series tends to zero exponentially since $r>0.99k$. Also $a_{r+1}/a_r=(m-r)2^{-r}/r<1$ in this range, and $a_{k-1}=\binom{m}{k}p_k\,k(k-1)2^{k-1}/[m(m-k+1)]\asymp 2^k k^{-11/2}$.

Let $y$ be the expectation of this truncated tall part under the fair seed. Cauchy–Schwarz on pairs of clique counts and (1) give $\mathbb E_{\rm fair}Y^2\le(1+o(1))y^2$, including pairs from different colors or sizes. The same upper bound holds under the valid seed law by the planted-edges comparison. Moreover $y\le w_t e^{-t/4}$, since the fair weight is uniform in the $t$-set and $m/N_t\le1/\sqrt2+o(1)$. Explicitly, the chance that at least $0.99t-1$ of the other $t-2$ vertices are planted is at most
$$
 \exp\big[(H(0.01)+0.99\ln(1/\sqrt2)+o(1))t\big]\le e^{-t/4},
$$
by selecting that many planted positions and sampling them without replacement. Here $H(x)=-x\ln x-(1-x)\ln(1-x)$ and the exponent coefficient is less than $-0.28$. Consequently the probability that $Y>t^2w_t$ anywhere is $O(m\sum_{t>k}t^{-4}e^{-t/2})=o(1)$, since $m=O(k2^{k/2})$.

## Completing all prefixes at once

With high probability over $H$ every future pair at every level has load $O(t^{-7/2})$, with one absolute constant. Fix such a seed. At level $t>k$ retain only clique constraints on supports $Q$ with $|Q\cap[N_s]|<s$ for every $k\le s<t$. At the smallest violated level any violating support meets this test, since otherwise it contains a smaller monochromatic forbidden clique in the earlier prefix. Thus avoiding the retained events suffices.

For a retained level-$t$ constraint, the number of its future edges in $[N_s]$ is at most $\binom{\min(s,t)}2$. Its total neighboring probability, summed over every level, is at most
$$
 C\sum_{s>k}\min(s,t)^2 s^{-7/2}=O(k^{-1/2}).
$$
Each possible event has at least one future edge. For every finite top level the asymmetric local lemma, with weights twice the individual conditional probabilities, gives a simultaneous completion. The finite completions form a finitely branching tree when restricted to earlier prefixes. An infinite branch supplies the required single coloring. All probability assertions about the seed precede this existence argument. It supplies no efficient sampler for the valid seed or its completions.

## How often does a fair one-step completion succeed?

Put $h=k+1$, $N=N_h$, and $\mu_t=\binom{N_t}{t}p_t$. For a valid seed $H$ let $Z(H)$ be the probability that independently coloring its unassigned pairs on $[N]$ gives a valid upper host. Under the uniform valid seed law,
$$
 -\frac{\ln Z(H)}{\mu_h}\ \longrightarrow\ 2\qquad\text{in probability}.
$$
In particular an extendible seed typically has a doubly exponentially small success probability on one blind trial. The count of its labeled valid completions is $2^{\binom N2-\binom m2}Z(H)$.

For the upper bound on $Z$, write $q_t$ for the probability a fair coloring on $N_t$ avoids monochromatic $K_t$. At each single level $\log q_t=-(2+o(1))\mu_t$ by the one-level dependency estimates in the reverse sampling proof. Conditioning in the other order gives
$$
 \mathbb E_H Z(H)
 =q_h\,\frac{\Pr([m]\text{ valid at }k\mid[N]\text{ valid at }h)}{q_k}.
$$
The numerator in this fraction has log $-(2+o(1))\mu_k$ by the fixed-set estimate there. Since $\mu_h\sim2\mu_k$, Markov's inequality gives $Z(H)\le\exp[-(2-\epsilon)\mu_h]$ with high probability for every fixed $\epsilon>0$.

For the lower bound, sum the conditional event probabilities over all upper cliques and both colors. With high probability this sum is at most $(2+o(1))\mu_h$. Indeed the proof for at most $0.99h$ planted vertices applies with **no fixed endpoints**, with reference sum $2\mu_h$ in place of $w_h$. For $i$ shared vertices the possible edge gain is then only $2^{\binom i2}$, and the same $k$th moment bounds the chance of exceeding $(1+k^{-1/3})2\mu_h$ by $o(1)$. For the remaining supports the first moment is $O(\mu_h e^{-h/4})$ by the planted-position bound and the comparison of planted laws.

On the same high-probability event, the sum of probabilities of neighbors of any constraint is at most $\eta=O(h^2h^{-7/2})=o(1)$, and each individual probability is $o(1)$ since each possible clique involves a future pair. If $u$ is a constraint's probability, assign it weight $(1+2\eta)u$. For all large $k$, the neighboring product is at least $1-(1+2\eta)\eta\ge1/(1+2\eta)$. The local-lemma product lower bound for avoiding every constraint therefore gives $Z(H)\ge\exp[-(2+o(1))\mu_h]$ as claimed. [Fixed-set and single-level estimates](CONSECUTIVE_RESTRICTIONS.md)

## Generating the seed and repairing a completion

The infinite extension theorem also holds with high probability for a seed produced by the Moser–Tardos algorithm. Start with independent fair edges on $[m]$ and, while a monochromatic $K_k$ is present, redraw all its edges independently. Haeupler, Saha and Srinivasan prove that the output obeys the same upper bound on the probability of any specified edge prescription used in the load proof. Every moment comparison for infinite extendibility is an upper bound on a nonnegative sum of such prescriptions. Thus the argument transfers. The opposite-direction rarity and the two-sided estimate for $Z(H)$ above were stated for the uniform valid laws. [Haeupler, Saha and Srinivasan, Theorems 2.1 and 2.2](https://arxiv.org/html/1001.1231)

For either seed law, with high probability a one-step completion has the following repair guarantee. Start the fresh edges on $[N_h]$ independently and fairly. When a monochromatic $K_h$ is found, redraw **only its fresh edges**. For a seed satisfying the load and total-mass bounds, the Moser–Tardos theorem bounds the expected number of redraw operations, conditional on that seed, by
$$
 \sum_i\frac{x_i}{1-x_i}\le(2+o(1))\mu_h,
$$
using the weights from the preceding section. The expected number of individual edge bits redrawn is $O(h^2\mu_h)=o(N_h^2)$ beyond the initial fill. This counts repairs and random bits. Finding or excluding a violating clique costs additional computation, and the proof supplies no polynomial-time bound for doing so. [Moser and Tardos, Theorem 1.2](https://arxiv.org/abs/0903.0544)
