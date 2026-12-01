# How much of a typical Ramsey coloring survives a smaller clique threshold?

Let $M_t=R(t,t)-1$. A coloring is valid at threshold $t$ if it has no monochromatic $K_t$. Put
$$
 A_t=(t/e)2^{t/2},\qquad S_t=\sqrt2 A_t,\qquad
 N_t=\lfloor S_t\exp(-5\ln(t)/t)\rfloor.
$$
Choose a uniformly random **labeled valid coloring** on $N_{k+1}$ vertices at threshold $k+1$. Let $L_j$ be the largest size of an induced subset valid at threshold $j$. Let $L_j^r,L_j^b$ be the corresponding maxima when only red or only blue cliques are forbidden. All logarithms below are natural.

**Theorem.** As $k\to\infty$, with probability tending to one, each of $L_k,L_k^r,L_k^b$ lies between
$$
 A_k\left(1+(1/2-o(1))\frac{\ln k}{k}\right)
 \quad\text{and}\quad
 A_k\left(1+(3/2+o(1))\frac{\ln k}{k}\right).
$$
In particular, the best induced subset retains $(1/2+o(1))N_{k+1}$ vertices. Spencer's lower bound gives $M_k\ge(1-o(1))S_k$, so $L_k/M_k\le 1/\sqrt2+o(1)$ with high probability. More generally, for every fixed $0<\epsilon<1$, simultaneously for all $\epsilon k\le j\le k$, all three maxima are $(1+o(1))A_j$. [Spencer’s lower bound](https://doi.org/10.1016/0097-3165(75)90071-0)

**Rarity of nesting.** An earlier construction gives a single infinite coloring with a valid prefix of size $N_t$ at every sufficiently large $t$. In the present host of exactly the same order, the log probability that *any* induced $N_k$-set is valid is
$$
 \log\Pr(L_k\ge N_k)=-(2+o(1))\binom{N_k}{k}2^{-\binom{k}{2}}
 \sim -\frac{2\cdot2^k}{\sqrt{2\pi}\,k^{11/2}}.
$$
An independent argument below the finite calculation also recovers this exponent. In the opposite sampling direction, almost every valid coloring at $N_k$ extends intact through **every** later $N_t$. [Proof of the infinite extension theorem](TYPICAL_NESTED_EXTENSION.md) The law at the true maximum host order $M_{k+1}$ is a separate question. Determining the limit of $R(k,k)^{1/k}$ requires control of those maximum orders. [Nested prefix construction](NESTED_RAMSEY_WITNESSES.md) · [Erdős #77](https://lefttosolve.com/p/Erdos77.erdos_77)

## Conditioning a smaller clique inside a valid host

Begin with independent fair edge colors. Let $h=k+1$, $N=N_h$, $p_t=2^{-\binom t2}$ and $\mu_t(n)=\binom nt p_t$, the expected number of cliques of one specified color. Let $B$ be the family of red and blue $h$-clique events on $[N]$. Conditioning on avoidance of $B$ gives the claimed uniform law. Fix a set $W$ of $m$ vertices and one or both colors, and let $F$ consist of all corresponding $j$-clique events on $W$. We will show
$$
 \log\Pr(W\text{ avoids every event in }F\mid B\text{ avoided})
 =-(b+o(1))\mu_j(m),                                      \tag{1}
$$
where $b$ is the number of colors specified. It suffices that $j\in[\epsilon k,k]$, $m\asymp j2^{j/2}$, $m\le N$, and $j^4\mu_j(m)/m^2=o(1)$. Errors are uniform if these hypotheses are uniform.

Assign each clique event of size $t$ weight $2p_t$, with dependency by common edge coordinates. All events of a single size $t$ on an $n$-set contribute total weight at most $4\mu_t(n)t(t-1)/(n(n-1))$ through any one edge. Stirling gives
$$
 \mu_t(N_t)\sim 2^t/(\sqrt{2\pi}\,t^{11/2}),\qquad
 \mu_t(A_t)/A_t\asymp t^{-3/2},                            \tag{2}
$$
where noninteger arguments are rounded down. Indeed $\binom nt=(1+o(1))n^t/t!$ in these ranges. Hence the total weight of all constraints touching any $O(k^2)$ specified edges is $o(1)$, for both $B$ and $F$. The asymmetric local lemma applies, since every constraint's neighboring product of $1-2p_t$ is $1-o(1)$. It also gives, for any event $D$ on $O(k^2)$ edges and any subfamily $I$ of constraints,
$$
 \Pr(D\mid I\text{ avoided})\le(1+o(1))\Pr(D).            \tag{3}
$$
To see the conditioning step, first avoid nonneighbors of $D$, jointly independent of $D$. Every successive neighboring constraint has conditional probability at most its assigned weight by the local-lemma induction. Dividing by their conditional avoidance probability proves (3). In particular, all the conditionings have positive mass. [Haeupler, Saha and Srinivasan, conditional local lemma](https://arxiv.org/abs/1001.1231)

Expose all small constraints in a fixed order after $B$. At the next small event $E$, let $I$ consist of the previous constraints with disjoint edge supports from $E$, and $J$ of the remaining previous constraints. Independence gives $\Pr(E\mid I\text{ avoided})=p_j$. Subtract the mass of intersections with $J$, then divide by a conditional survival probability at most one. Using (3) on each union of two supports yields
$$
 \Pr(E\mid I,J\text{ avoided})
 \ge p_j\left[1-(1+o(1))\sum_{H\in J}\Pr(H\mid E)\right]. \tag{4}
$$
The finite subtraction and denominator inequality are proved in Lean. [Finite lemmas](ConditionalCliqueWindow.lean)

Only same-color events contribute to the sum. For $(\ell,n)=(j,m)$ or $(h,N)$, their contribution is bounded by
$$
 \sum_{i=2}^{\min(j,\ell-1)}
 \binom ji\binom{n-j}{\ell-i}2^{-\binom\ell2+\binom i2}.   \tag{5}
$$
The current event is excluded. For the larger size this sum *includes* cliques containing the full smaller support. Rooting at the smaller event matters, since one large clique forces many smaller ones.

For $i\le\ell/2$ put $\beta=j\ell/(n-\ell)$. A uniform $\ell$-set intersects the fixed $j$-set in exactly $i$ vertices with probability at most $\beta^i$, by a union bound over choices of anchors. As $\binom i2=1+(i-2)(i+1)/2$, this part of (5) is bounded by
$$
 2\mu_\ell(n)\beta^2\sum_{r\ge0}(\beta 2^{\ell/4+1/2})^r=o(1).
$$
The prefactor tends to zero by the fourth-power hypothesis or (2). For $i>\ell/2$ put $d=\ell-i\ge1$. Then $\binom ji\le\ell^d$, and $\binom\ell2-\binom i2=d(\ell-(d+1)/2)\ge d(3\ell/4-1/2)$. This part is at most $\sum_{d\ge1}(\ell n2^{-3\ell/4+1/2})^d=o(1)$. Thus (4) and (3) bound the next conditional probability between $(1-o(1))p_j$ and $(1+o(1))p_j$. Multiplying the successive avoidance probabilities proves (1). This direct conditional estimate remains informative when the mean at the host level is exponentially larger than the mean being estimated.

## Taking the maximum over all vertex sets

For $m=\lceil A_k\exp(((3/2)\ln k+\ln\ln k)/k)\rceil$, (2) gives $\mu_k(m)/m\asymp\ln k$. The log number of choices of $W$ is at most $N\ln2=O(m)$. Equation (1) with either specified color shows that, with high probability, **every** such set contains both a red and a blue $K_k$.

For the lower bound, take a fixed set of $m_0=\lfloor A_k\exp((\ln k)/(2k))\rfloor$ vertices. Equation (3) for the host constraints bounds the conditional expected number of monochromatic $K_k$ in it by $(2+o(1))\mu_k(m_0)=O(m_0/k)$. With probability tending to one this number is at most $m_0\sqrt{\ln k}/k$, by Markov's inequality. Delete a vertex from each offending clique. The remaining set proves the stated lower bound for all three maxima.

For the uniform range, test $m_j=\lceil A_j\exp(4\ln j/j)\rceil$. Now $\mu_j(m_j)/m_j\asymp j^{5/2}$, while the log number of choices is $O(km_j)$. The upper failure probabilities sum to $o(1)$ over $\epsilon k\le j\le k$. On the fixed first $\lfloor A_j\rfloor$ vertices, (3) bounds the conditional expected clique count by $O(A_j j^{-3/2})$. The probability of more than $A_jj^{-1/4}$ deletions is $O(j^{-5/4})$, which also sums to $o(1)$. All these orders meet the fourth-power hypothesis, since $\mu_j(m_j)/m_j$ is polynomial and $m_j$ is exponential in $j$.

Finally set $j=k$, $m=N_k$. By (2) the fourth-power expression is $O(k^{-7/2})$. For one fixed set (1) gives log probability $-(2+o(1))\mu_k(m)$. Allowing all sets incurs an additive cost at most $N\ln2=o(\mu_k(m))$, proving the asserted rarity. This statement also bounds from above the chance of containing an actual $M_k$-vertex extremizer, since $M_k\ge N_k$ for all sufficiently large $k$.

## The exact calculation on 42 vertices

McKay supplies 328 known 42-vertex $(5,5)$ Ramsey graphs, one from each complementary pair in the data. Every 42-vertex host in the file avoids monochromatic $K_5$. The largest induced subset avoiding monochromatic $K_4$ has the following exact sizes. The unrestricted maximum is 17. [McKay’s catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

| Largest induced order | Hosts in the file | Including complements |
| --- | ---: | ---: |
| 14 | 64 | 128 |
| 15 | 264 | 528 |

Each lower bound has an explicit vertex mask. For sets of size 16 the verifier tests induced embeddings of every graph in the complete $(4,4;16)$ catalogue. For a host with a 14-vertex witness it excludes order 15 by splitting at the first vertex of a prospective 15-set. Each color neighborhood there has size at most eight by $R(3,4)=9$, hence at least six because their sizes sum to 14. The search tests both neighborhoods and all monochromatic four-cliques crossing them. Taking subsets then excludes every larger order. Replay with `python3 -B research/erdos77/verify_consecutive_restrictions.py --limit 328` from the repository root. The calculation describes this catalogue, whose completeness at order 42 is unknown. [Offline verifier](verify_consecutive_restrictions.py) · [Witness masks](certificates/consecutive_restriction_witnesses.json)

## Independent check of the rare-event exponent

For $m=N_k$, a second derivation uses the Janson–Suen inequality on the dependency graph. Consider the joint family of all large and small clique events, and then the large family on its own. Write $\lambda$ for the sum of event probabilities, $\delta$ for the maximum sum of neighboring probabilities and $\Delta$ for the sum of joint probabilities over unordered neighboring pairs. Edge incidence gives $\delta=O(k^{-7/2})$. Formula (5) gives $\Delta=O(k^{-7/2}\lambda)$: use it at each matching size, and count each mixed pair from its smaller end. Janson's inequality gives log avoidance at most $-\lambda+\Delta e^{2\delta}$. The asymmetric local lemma with weights $(1+O(k^{-7/2}))p_t$ gives the matching lower bound $-\lambda-O(k^{-7/2}\lambda)$, by multiplying the avoidance factors. The two values of $\lambda$ differ by $2\mu_k(N_k)$ and $\mu_{k+1}(N_{k+1})\sim2\mu_k(N_k)$. Subtraction and the union over vertex sets therefore recover the claimed log probability with additive error $O(k^{-7/2}\mu_k(N_k)+N_{k+1})$. [Janson’s correlation inequality](https://www2.math.uu.se/~svantejs/papers/sj121.pdf)
