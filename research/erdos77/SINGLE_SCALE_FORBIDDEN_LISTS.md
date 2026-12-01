# Realizing the complement of a prescribed list of ordered patterns

For every $k$ let $\mathcal F_k$ be a prescribed list of $q=q_k$ distinct red–blue patterns on the ordered vertex set $[k]$, with $\log(q+1)=o(k)$. There is an ordered coloring on
$$
n=\left\lfloor\frac{\sqrt2}{e}\,k2^{k/2}
  \exp\!\left(-\frac{\log(q+1)+5\log k}{k}\right)\right\rfloor
$$
in which the missing ordered $k$-patterns are exactly $\mathcal F_k$, for all sufficiently large $k$. Every allowed pattern has at least $(1-1/k)\mu$ occurrences on sorted $k$-subsets, where $\mu=\binom nk 2^{-\binom k2}$. Thus a list containing both monochromatic patterns gives a genuine Ramsey coloring at Spencer's leading constant. The coloring may depend on the prescribed list. All logarithms are natural.

## The dependency and joint-event bounds

Put $p=2^{-\binom k2}$ and start with independent fair edges. An event specifies one pattern on one support. It has probability $p$ and only depends on the edges of that support. For each support at most
$$
 d=\binom k2\binom{n-2}{k-2}
$$
supports intersect it in at least two vertices, including the support itself. Stirling's formula gives
$$
 \mu=\Theta\!\left(\frac{2^k}{(q+1)k^{11/2}}\right),
 \qquad
 (q+1)dp=O(k^{-7/2}).
$$
Give each event weight $2p$. The variables are independent, and the weighted sum of the neighbors of an event is $O(k^{-7/2})$ for a family with at most $q+1$ specified patterns per support. This verifies the local lemma, also if the events for one of these patterns are activated by independent marks, with probability $\theta$ per support.

Fix one occurrence $A$ on support $Q$. A distinct event $B$ on the same support is incompatible with $A$ if the patterns differ. If the support of $B$ meets $Q$ in $j$ vertices, for $2\le j<k$, then
$$
 \Pr(B\mid A)\le p\,2^{\binom j2}.
$$
Independent activation marks can only reduce this bound. Summing the right side over the other supports, for one pattern per support, gives
$$
 S=\sum_{j=2}^{k-1}
   \binom kj\binom{n-k}{k-j}p\,2^{\binom j2}
 =O\!\left(\frac{k^4\mu}{n^2}\right)+e^{-\Omega(k)}.
$$
For $j\le k/2$, bound the overlap probability by $(k^2/(n-k))^j$ and factor out the term of order $k^4/n^2$ at $j=2$. The remaining geometric ratio is bounded by $(k^2/(n-k))2^{(k/2+1)/2}=e^{-\Omega(k)}$. For $j>k/2$, put $u=k-j$ and bound the contribution at that overlap by $(kn)^u2^{-u(3k/4-1/2)}$. These terms sum to $e^{-\Omega(k)}$. In particular $(q+1)S=O(k^{-7/2})$, since $\log(q+1)=o(k)$.

## Conditioning and simultaneous occurrence

Let $D$ be the law conditional on all patterns in $\mathcal F_k$ being absent. It exists by the local lemma. Fix a permitted pattern $F$, write $X_F$ for its occurrence count, and attach a fresh independent Bernoulli mark of probability $\theta$ to each potential occurrence of $F$. Enumerate all its supports. At one step, let $A$ be the event that the current support realizes $F$ and is marked, and let $\mathcal H$ consist of the original forbidden events and the marked occurrences already excluded. Split $\mathcal H$ into $\mathcal H_{\mathrm{near}}$ and $\mathcal H_{\mathrm{far}}$ according to whether their supports share an edge with the current support. Conditional probabilities under exclusions are well-defined by the local lemma.

The event $A$ is independent of the exclusions for $\mathcal H_{\mathrm{far}}$. Dividing by the probability of additionally excluding the near events can only raise the nonnegative numerator. Subtracting the union of the near events from this numerator bounds the conditional occurrence probability below by
$$
 \Pr(A\mid \text{no }\mathcal H)
 \ge \theta p-\sum_{B\in\mathcal H_{\mathrm{near}}}
          \Pr(A\cap B\mid \text{no }\mathcal H_{\mathrm{far}}).
$$
The joint event $A\cap B$ uses only the edges of its two supports and their own marks. The conditional local lemma bounds each summand by its unconditioned probability times $(1-2p)^{-2(q+1)d}=1+O(k^{-7/2})$. The overlap estimate therefore bounds the entire sum by $O(k^{-7/2})\theta p$. This calculation is uniform in the permitted pattern and in the preceding exclusions. [Haeupler, Saha and Srinivasan, *New constructive aspects of the Lovász local lemma*, Theorem 2.1](https://arxiv.org/html/1001.1231#S2)

Multiplying the conditional probabilities of nonoccurrence over the supports gives
$$
 \mathbb E_D[(1-\theta)^{X_F}]
 \le \exp[-(1-O(k^{-7/2}))\theta\mu].
$$
Choose $\theta=1/(2k)$. The bound $-\log(1-\theta)\le\theta+\theta^2$ and Markov's inequality show that $X_F<(1-1/k)\mu$ has probability at most $\exp[-\Omega(\mu/k^2)]$ under $D$. Since $\mu=2^{k-o(k)}$, a union bound over at most $2^{\binom k2}$ patterns proves the result.
