# How much a clique repair must learn from the random graph

Let $G\sim G(n,1/2)$ be the red graph, let $M=\binom n2$, and let $M_k=R(k,k)-1$. An **edit mask** $F$ is any set of unordered vertex pairs. Applying it deletes $E(G)\cap F$ and costs $|E(G)\cap F|$. A fixed balanced $(k-1)$-partition supplies a comparison cost of $(1+o(1))M/(2k)$ at the exponential orders considered here.

**Theorem.** Fix $\delta>0$ and $0\le u<1$. For every sufficiently large $k$, every $n\ge2^{(1/2+\delta)k}$ and every fixed mask $F$,

$$
\Pr\left[G-F\text{ contains no }K_k,\quad |E(G)\cap F|\le uM/(2k)\right]
\le \exp[-c_{\delta,u}M/k]. \tag{1}
$$

The complement of the mask may contain arbitrarily many $K_k$. In particular, the probability bound applies when the choice of mask is a proposed repair that works only on some realizations of the red edges. DeMarco and Kahn proved that for fixed $r$, above a threshold depending on $r$, the largest $K_r$-free subgraph of a binomial random graph has the size of a maximum $(r-1)$-partite subgraph. Their theorem fixes $r$ before $n$ tends to infinity. Here $k$ grows with $n$ and (1) concerns the information used to choose a repair. [DeMarco and Kahn, *Turán's theorem for random graphs*](https://arxiv.org/abs/1501.01340)

## Cliques avoiding a sparse mask

Put $\varepsilon=(1-u)/2$. If $|F|\ge(1-\varepsilon)M/k$, the binomial lower tail for $|E(G)\cap F|$ proves (1), since $u<1-\varepsilon$. Suppose henceforth that $|F|<(1-\varepsilon)M/k$. Choose constants $s=1+\eta>1$ and $B>s$, and put $\ell=\lfloor sk\rfloor$, $m=\lceil Bk\rceil$. Choose $s$ close enough to one that $s(1-\varepsilon)<1$ and $s<1+2\delta$, then choose $B$ large enough that

$$
\frac{s(1-\varepsilon)}{1-s/B}<1.
$$

For a uniform $m$-set $S$, the expected number of pairs of $F$ in $S$ is at most $(1-\varepsilon)\binom m2/k$. If $F[S]$ has no independent $\ell$-set, Turán's theorem on its complement gives at least $(m^2/(\ell-1)-m)/2$ pairs of $F$ in $S$. The ratio of these bounds tends to the displayed constant. By Markov's inequality $S$ contains an independent $\ell$-set with probability at least $\rho>0$, uniformly in $F$. Condition on success and select one such set by a fixed rule. Its law $w$ satisfies, for every nonempty $J$,

$$
\Pr_{L\sim w}(J\subseteq L)\le C(m/n)^{|J|},\qquad C=1/\rho. \tag{2}
$$

Indeed all vertices of $J$ had to belong to the original uniform $m$-set. Every pair in every selected $L$ lies outside $F$.

## Bounding the load at edges under a nonuniform law

Choose a fixed $p$ with $2^{-(1+2\delta)/s}<p<1/2$ and draw $X\sim G(n,p)$. Put $h=\binom\ell2$ and $\mu=p^h$. Let $Z$ be the total $w$-mass of $\ell$-sets spanning cliques in $X$, so $\mathbb EZ=\mu$. Let $Z_e$ be the mass of those cliques containing the pair $e$, taking $Z_e=0$ when $e$ is absent. Conditional on $e$ being present, its mean is

$$
a_e=\frac{\mu}{p}\Pr(e\subseteq L)\le a_*:=\frac{\mu}{p}b,
\qquad b=C(m/n)^2.
$$

No lower bound on $a_e$ is needed. To control the large loads, draw $L,L'$ independently from $w$ and put $J=|L\cap L'|$. Conditional on $L$, (2) gives $\Pr(J\ge j\mid L)\le C(\ell m/n)^j$. If $e$ belongs to both sets and $J=j$, their two clique indicators conditional on $e$ being present have joint probability $p^{2h-2}p^{-(\binom j2-1)}$. At $j=2$ their conditional covariance is zero. Summing the other covariance terms over their $\binom j2$ common pairs gives

$$
\begin{aligned}
\frac{p\sum_e\operatorname{Var}(Z_e\mid e\in X)}{\mu a_*}
&\le b^{-1}\sum_{j=3}^{\ell}\binom j2 C(\ell m/n)^j
 p^{-(j-2)(j+1)/2}\\
&\le \ell^2\sum_{j=3}^{\ell}\binom j2
 \left(\frac{\ell m}{n}p^{-(\ell+1)/2}\right)^{j-2}=o(1).
\end{aligned} \tag{3}
$$

The base of the last power is $e^{-\Omega(k)}$ by the choice of $s,p$. All estimates are uniform over the mask and the selection rule. If $Z_e>2a_*$ then $Z_e\le 2(Z_e-a_e)^2/a_*$. By (3), discarding the cliques incident to all such heavy pairs costs $o(\mu)$ expected mass. Each remaining edge has load at most $2a_*$. Every remaining $\ell$-clique is present in $X-F$. Destroying all its $k$-cliques costs at least $\ell-k+1$ deletions, since removing one endpoint of each deleted edge leaves a clique. Thus, writing $T_k(X-F)$ for the minimum number of further edge deletions needed,

$$
\mathbb E T_k(X-F)\ge\frac{(\ell-k+1)(1-o(1))\mu}{2a_*}
=\Omega_{\delta,u}(M/k). \tag{4}
$$

For completeness, condition the fair graph $Y$ on $Y-F$ being $K_k$-free, an event of probability $q>0$. Reveal its edges in a fixed order with conditional red probabilities $t_i$. Using independent uniform numbers $U_i$, set $Y_i=1$ when $U_i\le t_i$ and $X_i=1$ when $U_i\le p$. Deleting $E(X)\setminus E(Y)$ suffices in $X-F$, so the expected deletion cost is at most $\sum_i\mathbb E(p-t_i)_+$. The tangent inequality

$$
t\ln(2t)+(1-t)\ln(2(1-t))\ge\ln((1-p)/p)(p-t)_+
$$

and the entropy chain rule give $-\ln q\ge\ln((1-p)/p)\mathbb E T_k(X-F)$. This proves (1) in the sparse-mask case. The underlying pair-cover truncation comes from Krivelevich, Sudakov, Vu and Wormald. Estimate (3) uses a single upper bound on the nonuniform pair loads. [Krivelevich et al., Lemma 2.2](https://users.monash.edu.au/~nwormald/papers/indept.pdf) · [Counting and the two-density coupling](AVOIDANCE_ENTROPY.md)

## Adaptive masks and the actual Ramsey root

Allow $F$ to depend on $G$ and on additional randomness. Let $S$ denote success at the budget in (1), and write $I(G;F\mid S=1)$ for mutual information in nats under the conditional law of a successful run. Whenever $\Pr(S)>0$,

$$
 I(G;F\mid S=1)+\ln(1/\Pr(S))\ge c_{\delta,u}M/k. \tag{5}
$$

Under the product of the fair graph law and the successful-run marginal law of $F$, the probability of $S$ is at most the bound (1). Under the successful-run joint law it is one. Data processing for relative entropy therefore bounds the divergence between these laws below by $c_{\delta,u}M/k$. The chain rule identifies it with $I(G;F\mid S=1)+D(\mathcal L(G\mid S=1)\Vert\mathcal L(G))$. The last term is at most $\ln(1/\Pr(S))$ because the density ratio is $\Pr(S\mid G)/\Pr(S)\le1/\Pr(S)$. This proves (5). In particular, choosing adaptively from a prescribed library of $\exp[o(M/k)]$ arbitrary masks still gives success probability $\exp[-\Omega(M/k)]$.

For **each fixed** $0\le u<1$, the following test is equivalent to $R(k,k)^{1/k}\to\sqrt2$. At every sufficiently large $k$, there exist $n=n_k\le M_k$ with $\ln(M_k/n)=o(k)$ and a repair rule for which the left side of (5) is $o(M/k)$. If the root is $\sqrt2$, take $n=\lfloor2^{k/2}\rfloor$ and the empty mask. The expected number of red $K_k$ tends to zero, and $n\le M_k$ for large $k$ by the two-color first moment. Conversely, if $\limsup (\ln M_k)/k>(\ln2)/2$, the stipulated orders satisfy $n\ge2^{(1/2+\delta)k}$ along a subsequence for a fixed $\delta>0$. Equation (5) then contradicts the test. The classical lower root finishes the equivalence. Monotonicity of $M_k$ also permits testing on an increasing sequence with consecutive index ratios tending to one. The existence of suitable repairs at near-maximum orders is the remaining condition.

## A repair below the partition cost at the classical scale

Fix $\alpha>0$ and $n=\lfloor\alpha k2^{k/2}\rfloor$. For fixed $0<u<1$ partition the vertices as evenly as possible into $r=\lceil k/u\rceil$ classes and delete all internal red edges. The number of internal pairs is $(u+o(1))M/k$, so their red cost is $(u+o(1))M/(2k)$ with probability tending to one. Every surviving red $K_k$ must use $k$ distinct classes. Delete a chosen red edge from each such clique. This last operation destroys all remaining red $K_k$.

If $W$ counts the surviving cliques, the transversal fraction among $k$-sets is $(1+o(1))(r)_k/r^k$. This follows by bounding each class size between $n/r-1$ and $n/r+1$, since $kr/n=o(1)$. Stirling's formula gives

$$
\ln((r)_k/r^k)=-k\psi(u)+O_u(1),\qquad
\psi(u)=1+(1/u-1)\ln(1-u).
$$

Before any edits the expected red clique count divided by $M/(2k)$ is asymptotic to $4k^{-3/2}(\alpha e/\sqrt2)^k/(\alpha^2\sqrt{2\pi})$. Multiplying by the transversal fraction gives

$$
\frac{\mathbb E W}{M/(2k)}
 = O_{\alpha,u}\!\left(k^{-3/2}
 e^{k[\ln(\alpha e/\sqrt2)-\psi(u)]}\right). \tag{6}
$$

Whenever $\ln(\alpha e/\sqrt2)\le\psi(u)$, including equality, the adaptive tail costs at most $M/k^2$ with probability $1-o(1)$ by Markov's inequality. Its possible choices form a library of size at most $\sum_{j\le M/k^2}\binom Mj=\exp[o(M/k)]$. Hence for any fixed budget $v>u$ the construction succeeds with probability $1-o(1)$ and takes $o(M/k)$ conditional information after capping the adaptive tail at $\lfloor M/k^2\rfloor$ on every run. Indeed conditional mutual information is at most the log size of this library. The preliminary partition is fixed.

Since $\psi$ increases from zero to one on $(0,1)$, every $\alpha<\sqrt2$ permits some fixed $u<v<1$ and therefore a constant saving against the partition benchmark. When $\alpha\le\sqrt2/e$, the unedited expected count already has ratio $O(k^{-3/2})$ to $M/(2k)$, including at $\alpha=\sqrt2/e$. One edge per clique then costs a vanishing fraction of that benchmark with probability tending to one and admits the same library bound. These constructions concern red-clique avoidance at the specified $n$. The relation between those orders and $M_k$ is exactly what the root test requires.
