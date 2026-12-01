# Counting extensions of a uniformly chosen Ramsey coloring

Let $M_k=R(k,k)-1$. Write $q_k(n)$ for the proportion of all labeled red-blue colorings on $n$ vertices that avoid a monochromatic $K_k$, and $D_k(n)=-\ln q_k(n)$. At the true extremal order $N=M_k$, the ratio $q_k(N)/q_k(N-2s)$ has a direct probabilistic meaning. Start with a uniformly chosen labeled $k$-avoider on $N-2s$ vertices, then choose every edge incident to the $2s$ new vertices independently and fairly. The ratio is the chance of success.

This extension probability bounds the actual growth from $M_{k-s}$ to $M_k$. For example, fix $s\ge1$. If $\limsup M_k^{1/k}>2$, then in **every residue class modulo $s$** a positive upper density of indices have extension probability at most $\exp(-c_s M_k)$ for some $c_s>0$. Conversely, sufficiently frequent indices with small local extension losses give an upper bound of $2$ on the limiting upper root. The counts in this comparison both use the ending clique threshold $k$.

## A finite comparison over $s$ thresholds

Fix $1\le s\le k-2$, $p=2^{-s}$, $m=M_{k-s}$, $L=R(s,k)$, and $n\ge L$ with $q_k(n)>0$. Use $R(1,k)=1$. Then

$$
\frac{q_k(n+2s)}{q_k(n)}
\le
\left[\frac{\binom Ls}{2^{\binom s2}}\right]^2
\Pr\!\left[\operatorname{Bin}(n,p)\le m\right].                    \tag{1}
$$

First fix any $k$-avoider of order at least $L$. Every $L$-subset contains a red $K_s$, since its blue graph has no $K_k$. Sampling an $L$-subset uniformly and then a uniform $s$-subset of it gives a red $K_s$ with probability at least $1/\binom Ls$. The same bound holds for blue. Consequently in any $k$-avoider on $n+2s$ vertices, two uniform disjoint $s$-sets in succession have probability at least $\binom Ls^{-2}$ of giving a red and a blue clique in that order. The remaining graph after the first draw still has order at least $L$. By invariance under relabeling, the same estimate holds for two prescribed $s$-sets when the whole coloring is a uniform labeled avoider.

Now take a fair coloring on $n+2s$ vertices. Prescribe the two sets to be red and blue cliques respectively. This has probability $2^{-2\binom s2}$, independently of the $n$ old vertices. Fix their coloring $H$. The common red neighborhood of the red clique in $H$ and the common blue neighborhood of the blue clique in $H$ are independent Bernoulli-$p$ vertex samples. For the whole coloring to avoid $K_k$, the first sample must contain no red $K_{k-s}$ and the second no blue $K_{k-s}$.

Let $A,B$ denote those two events evaluated on **one** Bernoulli-$p$ sample $S$ of $H$. They are decreasing under adding vertices, so Harris’s inequality gives $\Pr(A)\Pr(B)\le\Pr(A\cap B)$. On the intersection, $H[S]$ avoids both colors of $K_{k-s}$, whence $|S|\le m$. This bounds the product of the success probabilities for the original independent samples. Full avoidance also requires that $H$ itself avoid $K_k$. Comparing the resulting joint probability bound to the lower bound from relabeling proves (1). [T. E. Harris, *A lower bound for the critical probability in a certain percolation process* (1960)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/lower-bound-for-the-critical-probability-in-a-certain-percolation-process/E219E996BB4B19341B06E90E285B31D3)

## The local loss at the true endpoint

Lean checks Harris's inequality for real-valued decreasing functions on a finite independent Boolean sample, the induced red/blue avoidance comparison given the finite Ramsey forcing property, and the binomial tail recurrence at positive cutoffs. The comparison of counts of whole graphs and the deductions below have written proofs. [Lean module](PanelCorrelation.lean) · [Exact probabilities at thresholds three and four](EXTREMAL_CATALOGUE_COUNTS.md)

Let $k\to\infty$, $1\le s=s(k)=o(k)$ and $N=M_k$. Define

$$
J_k(s)=\ln\frac{q_k(N-2s)}{q_k(N)}.
$$

The binomial Ramsey upper bound gives $\ln R(s,k)=o(k)$. The classical lower bound gives $\ln N\ge((\ln2)/2-o(1))k$. Thus $n=N-2s\ge L$ eventually, $pn$ grows exponentially and $\ln\binom Ls=O(k^2)=o(pn)$. Applying the binomial lower-tail bound to (1) gives

$$
\frac{J_k(s)}{2^{-s}N}
\ \ge\ \frac12\left(1-\frac{2^sM_{k-s}}{N}\right)_+^2-o(1).        \tag{2}
$$

In passing from $n$ to $N$ the positive part makes the estimate uniform even when $m>pn$. In particular,

$$
J_k(s)=o(2^{-s}N)\quad\Longrightarrow\quad
M_k\le(1+o(1))\,2^s M_{k-s}.                                       \tag{3}
$$

For the residue-class claim, let $A=\limsup M_k^{1/k}>2$ and choose $2<b<A$. On each residue class modulo the fixed $s$, the limiting upper root is $A$ by monotonicity and the bounded gap between its indices. Let $C>b$ bound all sufficiently large consecutive ratios, enlarging it so that $C>A$. Telescoping $s$-step ratios along the class shows that the indices with $M_k/M_{k-s}\ge b^s$ have upper density at least $\ln(A/b)/\ln(C/b)$ within that class. Indeed, each such ratio is at most $C^s$, and all others are below $b^s$. By (2) the extension probability there is at most $\exp(-c_{b,s}N)$ for any fixed $0<c_{b,s}<2^{-s-1}(1-(2/b)^s)^2$ and all sufficiently large qualifying indices. Markov’s inequality gives a statement about individual hosts. All but an $e^{-c_{b,s} N/2}$ fraction of the uniformly sampled labeled hosts admit at most an $e^{-c_{b,s} N/2}$ fraction of the possible extensions. [Conlon, Fox and Sudakov, remark after Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf)

## How high and low subsequences can be separated

Let $k_i$ be increasing checkpoints with gaps $s_i=k_i-k_{i-1}=o(k_i)$. Suppose $J_{k_i}(s_i)=o(2^{-s_i}M_{k_i})$ there. Summing (3) over successive checkpoints yields $\limsup M_k^{1/k}\le2$, with monotonicity filling the intervals. Bounded gaps suffice even if the indices outside the checkpoint set have large local losses. For checkpoints $u<v$ tending to infinity with $v/u\to\lambda<\infty$ and roots tending to $a$ at $u$ and $b$ at $v$, summation on that interval gives

$$
\lambda\ln b\le\ln a+(\lambda-1)\ln2.
$$

For $a<b<2$, this requires $\lambda\ge\ln(2/a)/\ln(2/b)$. Thus a faster rise between such subsequences forces large local losses at intervening checkpoints.

The forced losses have a density bound without an entropy hypothesis. Take any intervals $[u_i,v_i]$ with $u_i\to\infty$, $v_i/u_i\to\lambda>1$, and endpoint roots tending to $a,b$. Suppose $z=(\lambda\ln b-\ln a)/(\lambda-1)>\ln2$. Fix $s$ and choose $2<b'<e^z$. In every residue class modulo $s$, the lower limiting fraction of indices in these intervals with $M_k/M_{k-s}\ge (b')^s$ is at least $(z-\ln b')/(\ln C-\ln b')$. Indeed moving each endpoint to the nearest index of the residue class inside its interval changes $\ln M$ by $O_s(1)$ by the bounded consecutive ratio. Telescoping gives an average logarithmic growth per index tending to $z$; each ratio is bounded as in the residue-class argument above. All qualifying indices have exponentially small extension probability by (2). This applies even to a rise with both endpoint roots below two.

There is also a test using the total count at each checkpoint. Fix $\epsilon>0$. Whenever $s=o(k)$ and $N\ge(1+\epsilon)2^sM_{k-s}$,

$$
D_k(N)\ \ge\ c_\epsilon\frac{N^2}{s2^s}                              \tag{4}
$$

eventually. To see this, apply (1) successively in steps of $2s$ ending at $N$. Use just the steps starting at $n\ge(1-\epsilon/[2(1+\epsilon)])N$. On each, $m/(pn)\le 2/(2+\epsilon)$, and the binomial tail supplies a logarithmic loss $\Omega_\epsilon(pN)$. The log of the prefactor is $O(k^2)$ and can be absorbed. There are $\Omega_\epsilon(N/s)$ such steps. For instance, if $D_{k_i}(M_{k_i})=O(M_{k_i}^2/k_i)$ at checkpoints with $s_i\le(1-\delta)\log_2 k_i$ for a fixed $\delta>0$, then $s_i2^{s_i}/k_i\to0$. Equation (4) gives the growth bound in (3) at those checkpoints and the same upper-root and separation conclusions.

The one-step star-diameter estimate can charge a large total loss at the index of a large single jump. Here the full gap $s$ is tested using colorings at its **ending index** and can be detected from the last $2s$ vertices alone. Proving that these local losses are small along sufficiently frequent checkpoints remains open; high loss is compatible with (1). These counting restrictions leave the existence of the Ramsey root limit unresolved. [Star diameter and total entropy](STAR_DIAMETER.md) · [Counting above the random lower-bound scale](AVOIDANCE_ENTROPY.md)

## Finite replay

The checker counts all labeled colorings through eight vertices for $k=3,4$, using isomorphism within each of two fixed vertex sets and exact enumeration of every coloring between the sets. Equation (1) holds in all 12 applicable cases. There are 55,881,692 labeled $K_4$-avoiders on eight vertices. With two disjoint prescribed pairs, the probability of avoidance together with a red first pair and blue second pair is $3441097/67108864$. This strictly satisfies both intermediate bounds in the proof of (1). [Exact Python replay](verify_extremal_count_transfer.py)

For $s=2$, the checker separately enumerates every pair of independent Bernoulli-$1/4$ subsets and every shared subset in two fixed colorings. The last column is the exact binomial probability from (1).

| Red graph of the host | Forbidden clique size in each sample | Independent samples | Shared sample | Binomial tail |
|---|---:|---:|---:|---:|
| Five-cycle | 2 | $613089/1048576$ | $81/128$ | $81/128$ |
| A triangle and three isolated vertices | 3 | $233037/262144$ | $3645/4096$ | $4095/4096$ |

Harris’s inequality is strict in both examples. The five-cycle attains equality in the binomial bound because every pair has a color. In the second example some five-vertex samples already contain a monochromatic triangle, giving strict inequality there too.
