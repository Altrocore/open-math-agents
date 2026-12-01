# How rare are Ramsey avoiders sampled from a graphon?

Write $M_t=R(t,t)-1$. In a sample from a graphon $W$, vertices receive independent uniform labels in $[0,1]$. Conditional on the labels, each pair is independently red with probability $W(x,y)$. Let $A_t(W,n)$ be the probability that neither color contains $K_t$.

**Theorem.** Fix $b>\sqrt2$ and $n=\lfloor b^t\rfloor$. If $W_t\to W$ in $L^1$ after measure-preserving relabelings, then for every fixed $K>0$,
$$
A_t(W_t,n)\le e^{-Kn}\qquad\text{for all sufficiently large }t.
$$
This includes a constant sequence and requires no rate of convergence. It also holds uniformly over any family precompact in this metric, by applying the statement to a convergent subsequence of any purported counterexamples. The dependence of the starting index on the family and on $K$ matters for the Ramsey problem.

## A finite approximation lemma

Assign each of $n$ vertices one of $Q$ types. A symmetric table predicts a color for every pair of types, including equal types. On each actual vertex pair call the prediction *weak* if some specified test fails. Suppose at most $\epsilon\binom n2$ predictions are weak. Fix $0<d<1$, choose an integer $s>4/d$, and set $F=R(s,s)$ and $H=\max\{Q,F^2\}$. For sufficiently small $\epsilon=\epsilon(d)>0$ and $n\ge8H$, there is a set $A$ of at least $s n/(8H)$ vertices and a color $c$ such that at most a $d$ fraction of its pairs are weak or predicted in the other color.

To prove this, divide each type into chunks of size $L=\lfloor n/(4H)\rfloor$ and discard its remainder. The resulting $D$ chunks cover at least $3n/4$ vertices and $D\ge3H$. Among all pairs of distinct chunks, the average fraction of weak vertex pairs is at most $4\epsilon$, since their total number of vertex pairs is $\binom D2 L^2\ge\binom n2/4$. Choose $F$ distinct chunks uniformly. The probability that some selected chunk pair has weak fraction greater than $d/2$ is at most $8\binom F2\epsilon/d$. Choose $\epsilon$ so that this is less than one. Every chunk pair has a single table color, even if its two chunks have the same type. Finite Ramsey gives $s$ chunks with all cross predictions in a common color. Inside their union the within-chunk fraction is at most $1/s$ and the weak cross fraction at most $d/2$. This proves the lemma.

**Deterministic consequence.** For $b>1$ and $0\le\gamma<1$, there is an $\epsilon(b,\gamma)>0$ such that every sufficiently large $K_t$-avoiding two-coloring on $n\ge b^t$ differs on at least $\epsilon(b,\gamma)\binom n2$ pairs from every table with $Q\le n^\gamma$ types. Apply the lemma with a wrong color prediction as the weak-pair test. Its set $A$ has order at least $c n^{1-\gamma}$. By the Erdős–Szemerédi density theorem choose $d$ such that any sufficiently large graph on $m$ vertices of density at most $d$ has a clique or independent set of size at least $2\log m/((1-\gamma)\log b)$. Apply this to the opposite-color edges in $A$. That set would contain a monochromatic $K_t$, a contradiction. Here and below logarithms are natural. The literature on diverse neighborhoods in Ramsey graphs gives related deterministic restrictions. [Erdős and Szemerédi, Theorem 2](https://doi.org/10.1007/BF02018669) · [Kwan and Sudakov on neighborhood diversity](https://academic.oup.com/imrn/article/2020/6/1621/4962419)

In fact, suppose a sequence of such colorings has a type table making only $o(n^2)$ errors. For every $\gamma<1$, the largest $\lfloor n^\gamma\rfloor$ types together contain $o(n)$ vertices. Indeed, a subsequence where they contained at least $\theta n$ vertices for fixed $\theta>0$ would again have $o(1)$ error fraction on their union. On that union apply the deterministic result with any slightly larger exponent $\gamma'<1$ and any fixed base strictly between $1$ and $b$. In particular, the type of a uniform random vertex has Shannon entropy $(1-o(1))\log n$. Outside the largest $\lfloor n^\gamma\rfloor$ types every type has probability at most $1/(\lfloor n^\gamma\rfloor+1)$, and letting $\gamma$ approach one proves the lower bound. There are at most $n$ occupied types, which gives the upper bound. This statement applies at the true maximum order as well.

The exponent condition on the number of types matters. At orders $n=2^{t/2}t^{1-o(1)}$, examples with $o(n)$ types approximate genuine avoiding colorings to within $o(n^2)$ edge changes. As exact small examples, the best tables with at most two types miss 3 of 10 edges of the pentagon and 52 of 136 edges of Paley(17). Enumerating all vertex bipartitions gives the minima, and a separate pass checks the attaining partition against each of the eight possible tables. [Construction and exact finite bound](APPROXIMATE_TYPE_EXAMPLE.md) · [Finite replay](verify_two_type_distance.py)

## Independent edges after the labels are fixed

Let $a=\log b$. Choose $p<1/2$ and $\xi>0$ such that $a-\xi>\tfrac12\log(1/p)$ and $\xi<a/8$, with $p>0$. Write $\ell=\lfloor e^{\xi t}\rfloor$. Choose $d_1>0$ by Erdős–Szemerédi so that every sufficiently large graph of density at most $d_1$ on $\ell$ vertices has a clique or independent set of order at least $t$. This follows by taking coefficient $2/\xi$ in the logarithmic lower bound. Use $d=d_1/4$ in the finite lemma. A weak prediction now means that its predicted color has edge probability less than $p$.

Fix any array of independent pair trials satisfying the lemma's weak-pair hypothesis with a fixed number $Q$ of types. The set $A$ has $N\ge c_Q n$ vertices. For its chosen color draw an auxiliary graph $D'$ on $A$, joining pairs where that color's probability is less than $p$. Its density is at most $d$. A uniform $\ell$-vertex subpool has expected $D'$-density at most $d$, so with probability at least $3/4$ its density is at most $d_1$. In any such subpool choose a homogeneous $t$-set for $D'$ by a deterministic rule. Every pair of the chosen set has probability at least $p$ in one common color. An independent set gives the original color, and a clique gives the opposite color since $1-p>p$. One common color is selected on an event of probability at least $3/8$. Condition on that event and write $\nu$ for the law of the chosen set. For any $j$-set $I$,
$$
\nu\{T\supseteq I\}\le 3(\ell/N)^j .
$$
This uses only subpool inclusion, before revealing any edge trials.

For any subset $I$ of a candidate, let $P_I$ be the probability that all its edges take the selected color. Thus $P_I\ge p^{\binom{|I|}{2}}$. The maximum over candidates $T$ of the weighted sum over all candidates sharing an edge, including $T$ itself, satisfies
$$
R_*=\max_T\sum_{T':\,|T\cap T'|\ge2}\frac{\nu(T')}{P_{T\cap T'}}
\ \le\ 3\sum_{j=2}^t \binom tj(\ell/N)^j p^{-j(j-1)/2}\ \le\ n^{-3/2}
$$
eventually. For $2\le j<J$ fixed, the sum is at most $\exp[-2(a-\xi)t+O_J(\log t)]$. For $j\ge J$ use $\binom tj\le t^j$: the summands are at most $3\exp[-j((a-\xi-\tfrac12\log(1/p))t-O_Q(\log t))]$. Take $J$ large enough that $J(a-\xi-\tfrac12\log(1/p))>2a$.

Set $z=1/R_*$. For each candidate $T$ draw an independent extra coin with success probability $z\nu(T)/P_T$, which is at most one by the identical-candidate term. Count cliques whose coins also succeed. The mean count is $z$ and the sum of joint success probabilities over ordered distinct overlapping candidates is at most $z^2R_*=z$. Janson's lower-tail inequality therefore bounds the probability of zero successes by $\exp(-z/2)$. Absence of any monochromatic $K_t$ implies zero successes. Conditional failure is thus at most $\exp(-n^{3/2}/2)$ for every qualifying array, uniformly at fixed $Q$. [Janson and Warnke, inequality (2)](https://arxiv.org/pdf/1406.1248#page=1)

## The cost of atypical vertex labels

Fix $K>0$. Approximate the symmetric indicator $\mathbf1_{\{W\ge1/2\}}$ in measure by a symmetric zero-one table on a finite dyadic partition, to arbitrarily small error. For example, average the indicator on the dyadic squares and round at $1/2$. Dyadic conditional expectations converge to the indicator in $L^1$. Outside the approximation error the predicted color has probability at least $1/2$ under $W$. Under $W_t$ a weak prediction there requires $|W_t-W|>1/2-p$. Consequently the weak-pair probability for two independent labels can be made at most any prescribed $\eta>0$ for all sufficiently large $t$, with one fixed finite partition. Relabeling preserves the sampling law.

Partition the pairs of the $n$ sample positions into perfect or nearly perfect matchings by the round-robin construction (add one dummy position for odd $n$). Each of the at most $n$ matchings has $m=\lfloor n/2\rfloor$ pairs with independent labels across its pairs. If more than an $\epsilon$ fraction of all pairs are weak, one matching exceeds that fraction. Its chance of doing so is at most $(e\eta/\epsilon)^{\epsilon m}$ by the binomial Chernoff bound. Choose $\eta$ small enough that $n(e\eta/\epsilon)^{\epsilon m}\le e^{-(K+1)n}$ eventually. The finite-array result handles the remaining labels, proving the theorem. In particular, neither a bound on the graphon's number of types nor a polynomial rate of convergence to it is an assumption on the input sequence.

## Rare avoidance requires many approximate types

There is a quantitative version for changing graphons. Fix $0<\gamma<a-\tfrac12\log 2$. Suppose each $W_t$ has a finite or countable vertex partition with a color table such that its predicted color has probability less than $p$ on a set of pair measure $o(1)$. Here take any $0<p<1/2$ sufficiently close to $1/2$ that $a-\gamma>\tfrac12\log(1/p)$. If $A_t(W_t,n)\ge e^{-Kn}$ along a subsequence, the total mass **outside** the largest $Q=\lfloor e^{\gamma t}\rfloor$ types has lower limit at least $e^{-K}$ along that subsequence.

To see this, fix $\theta>0$. The matching estimate shows that any fixed positive empirical weak-pair fraction is exceeded with probability $e^{-\omega(n)}$. On the remaining event, suppose at least $\theta n$ labels lie in the top $Q$ types. Repeatedly apply the finite lemma to the remaining vertices of these types, taking the tolerance of the original empirical fraction small enough in terms of $\theta$ and $d$. Until at least $\theta n/2$ vertices have been removed, restriction multiplies the global weak fraction by at most $5/\theta^2$ eventually. At each step remove the $s$ chunks provided by the lemma. Every removed set has size $N$ between two fixed positive multiples of $n/Q$ (constants may depend on $\theta,d$). The sets are disjoint, with total order at least $\theta n/2$.

On each removed set repeat the subpool and Janson proof with $a-\gamma$ in place of $a$ and a corresponding $\xi,d$. It gives conditional failure at most $\exp(-N^{3/2}/2)$ uniformly, since $\log N=(a-\gamma)t+O(1)$. The events on these sets use disjoint edge trials after the labels are fixed. Their joint failure probability is at most $\exp[-c_\theta n(n/Q)^{1/2}]$. This is $e^{-\omega(n)}$. Write $q_t$ for the mass outside the top $Q$ types. Thus
$$
A_t(W_t,n)\le \Pr\{\operatorname{Bin}(n,1-q_t)<\theta n\}+e^{-\omega(n)}
$$
for each fixed $\theta>0$. On any further subsequence with $q_t\to q<1$ and $0<\theta<1-q$, the binomial lower-tail exponent is at least $D(\theta\Vert1-q)$ per vertex, where $D$ denotes binary relative entropy. For $q=0$ it diverges. Letting $\theta\downarrow0$ gives $K\ge-\log q$, as claimed. The case $q=1$ already satisfies the inequality.

For tables predicting a most probable color with error of measure $o(1)$, the requirement on $p$ holds for every $\gamma<a-\tfrac12\log2$. The Shannon entropy $H_t$ of their type masses therefore satisfies $\liminf H_t/t\ge e^{-K}(a-\tfrac12\log2)$. This remains a necessary condition. [A direct finite bound for exact step models](TYPE_ENTROPY.md)

## What this says about the actual Ramsey numbers

The starting index of the theorem depends on the graphon. This dependence is unavoidable along any sequence of feasible Ramsey orders. Suppose $n_t=\lfloor b^t\rfloor\le M_t$ infinitely often. For **any prescribed** $g(t)\to\infty$ there is one fixed zero-one graphon with
$$
A_{t_i}(W,n_{t_i})\ge \exp[-g(t_i)n_{t_i}]
$$
along a subsequence. Take disjoint blocks of masses $\alpha_i=1/(i(i+1))$ and thin the feasible indices until $1-\log\alpha_i\le g(t_i)$. In block $i$ encode a genuine avoiding coloring on $M_{t_i}$ equal cells. Edges inside a cell and between different blocks can have either color. Drawing $n\le M$ labels in different cells of an $M$-cell block has conditional probability $(M)_n/M^n\ge n!/n^n\ge e^{-n}$, where $(M)_n=M(M-1)\cdots(M-n+1)$. Including the block probability $\alpha_i^n$ proves the claim. In the other direction $A_t(W,n)=0$ for every $W$ as soon as $n>M_t$.

One can see both the upper and the lower limiting roots in a single **mixture**. Draw an integer $j\ge2$ with probabilities $w_j=1/[j(j-1)]$ once for the entire infinite coloring. Given $j$, use a graphon with $M_j$ equal cells encoding a maximum $K_j$-avoider, with arbitrary internal colors. Denote the resulting avoidance probability by $A_t^{\rm mix}(n)$. If $n<M_t$, the choice $j=t$ alone gives
$$
-\frac{\log A_t^{\rm mix}(n)}{n}
\le \frac{\log(t(t-1))}{n}+\frac{n-1}{2(M_t-n+1)} .
$$
Indeed $-\log(1-i/M_t)\le i/(M_t-i)$ for $0\le i<n$. In particular the left side tends to zero whenever $n=\lfloor b^t\rfloor$ and $M_t/n\to\infty$. When $n>M_t$ it is infinite. For $b$ strictly between the lower and upper limiting roots these alternatives occur on separate subsequences; for $1<b$ below the lower limiting root the ratio tends to zero along the entire sequence.

Consequently, proving for every $b>\sqrt2$ and every fixed mixture an eventual upper bound $A_t^{\rm mix}(\lfloor b^t\rfloor)\le e^{-c n}$ with some $c>0$ would prove that the Ramsey root tends to $\sqrt2$, using the classical lower bound. The first theorem proves a stronger rate for each individual fixed component. Passing that estimate through the mixture would require control of components depending on $t$. The example explicitly identifies the missing uniform estimate and uses the unknown extremal colorings themselves, so it does not compute the root.
