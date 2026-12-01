# How large can a Ramsey coloring with a predictable cut be?

Let $R(u,v)$ be the order forcing a red $K_u$ or a blue $K_v$. A $k$-avoider is a red–blue complete graph containing no monochromatic $K_k$. Split its vertices into two sets of size $n$. Two parties each see an independent uniform vertex from their own side and try to predict the edge color. They know the graph and the cut. They can exchange messages, share independent public randomness $U$, and use independent private randomness. The output is determined by the transcript $T$ and $U$. Its external information cost, in nats, is $I((X,Y);T\mid U)$. A local output can always be announced with one extra bit.

For each $k\ge3$, let $P_k(b,\epsilon)$ be the maximum total order $2n$ of a $k$-avoider admitting such a cut with information at most $b$ and prediction error at most $\epsilon$. For any nonnegative sequences $b_k=o(k)$ and $\epsilon_k=o(1)$, put $s=\lceil k/2\rceil$ and $D=R(s,k)$. Then
$$
 2(D-1)\ \le\ P_k(b_k,\epsilon_k)\ \le\ D\exp(o(k)).                    \tag{1}
$$
In particular $k^{-1}\ln P_k-k^{-1}\ln D\to0$, even if the off-diagonal growth rate itself has no limit. For a concrete consequence, the elementary binomial bound gives an upper exponential base of $3\sqrt3/2$. Applying Theorem 1 of Gupta, Ndiaye, Norin and Wei at aspect $1/2$ improves this to
$$
 \limsup_{k\to\infty}P_k(b_k,\epsilon_k)^{1/k}
 \ \le\ (3\sqrt3/2)\exp[-(43/400)e^{-1/2}] < 2.435 .
$$
Their exponent adjustment is $(-0.25x+0.03x^2+0.08x^3)e^{-x}$ at aspect $x$, with uniform $o(k)$ error. [Gupta, Ndiaye, Norin and Wei, Theorem 1](https://arxiv.org/html/2407.19026v2#S1.Thmtheorem1)

## Extracting a nearly monochromatic rectangle

Here the two sides can have different orders $n_1,n_2$. Write $H_n=\sum_{i=1}^n1/i$. For any $\epsilon<t<1$ there are subsets of orders $w_1,w_2$ whose cross edges have density at least $1-t$ in one color and whose combined logarithmic shrinkage satisfies
$$
 \ln(n_1/w_1)+\ln(n_2/w_2)
 \ \le\ L/(1-\epsilon/t),\qquad L=b+\ln H_{n_1}+\ln H_{n_2}.              \tag{2}
$$

Conditioned on public randomness and a transcript, the joint input distribution factors into the two endpoint posteriors. For a fixed transcript each outgoing message imposes a condition on just its sender's input and private tape. Independence gives the factorization after averaging over those tapes. For either posterior sort the probabilities $p_i$ in decreasing order and let $p_{n+1}=0$. It is exactly a mixture of the uniforms on its top $j$ points with weights $j(p_j-p_{j+1})$. For the random prefix size $J$, nonnegativity of relative entropy to the weights $1/(iH_n)$ gives
$$
 H(p)\le\textstyle\sum_i p_i\ln i+\ln H_n\le\mathbb E\ln J+\ln H_n.
$$
Draw the two prefix sizes independently conditioned on the transcript. Since their uniforms reconstruct the input posterior, the expected disagreement density on the resulting rectangle is the protocol error. Expected total log shrinkage is at most $L$, using the entropy identity for external information. Rectangles with disagreement at most $t$ have probability at least $1-\epsilon/t$. Their conditional mean shrinkage is at most the right side of (2). This proves the extraction, including zero-error protocols. [Product-posterior argument and its multi-block version](BLOCK_COMMUNICATION.md)

## Two joined cliques

Assume red has cross density $p>0$ on disjoint sets of orders $w_1,w_2$. For $1\le u<k$, put $S=R(u,k)$ and $V=R(k-u,k)$. For every integer $d\ge1$,
$$
 w_1p^d\le S-1+\binom{w_1}{u}\left(\frac{V-1}{w_2}\right)^d.          \tag{3}
$$
Choose $d$ independent uniform columns, with replacement. Convexity gives at least $w_1p^d$ expected rows adjacent in red to every sampled column. Any red $u$-clique among the rows has fewer than $V$ common red columns. Otherwise those columns contain a red $(k-u)$-clique, completing a red $K_k$, since there is no blue $K_k$. From the common rows delete one vertex for each surviving red $u$-clique. The remaining rows avoid red $K_u$ and blue $K_k$, hence number at most $S-1$. Summing the survival probabilities of the possible cliques gives (3). The same proof works with any two sizes whose sum is at least $k$, with the corresponding $S,V$. [Dependent random choice, Fox and Sudakov](https://arxiv.org/abs/0909.3271)

For equal orders, trim the larger extracted side uniformly to $w=\min(w_1,w_2)$ and retain a choice preserving at least the original red density. Take both clique sizes equal to $s=\lceil k/2\rceil$. If $g=\ln(w/D)>0$, set $d=\lceil s\ln w/g\rceil$ in (3). The second term is at most one since it is at most $w^s(D/w)^d$. In particular $wp^d\le D+1$. Writing $\ell=-\ln(1-t)$ gives
$$
 g\le \ln(1+1/D)+\ell+\frac{s\ln(w)\ell}{g}.
$$
For $g>0$, $g\le a+c/g$ implies $g\le a+\sqrt c$ when $a,c\ge0$. Since $w\le n$ for a balanced input, (2) proves the finite estimate
$$
 \ln(n/D)\le
 \frac{b+2\ln H_n}{1-\epsilon/t}
 +\ln(1+1/D)+\ell+\sqrt{s\ln n\,\ell}.                                \tag{4}
$$
This also holds when $w\le D$. Now $n<4^k$ and $\ln H_n=O(\ln k)$. Choose $t=\max(\sqrt{\epsilon_k},1/k)$ for all sufficiently large $k$. The right side of (4) is $o(k)$, proving the upper half of (1).

For the lower half, take two copies of a coloring on $D-1$ vertices avoiding red $K_s$ and blue $K_k$, and join the copies with red edges. Each red clique has size at most $2(s-1)<k$ and blue cliques stay in one copy. Constant prediction is perfect. Conversely, in any balanced coloring with all cross edges red, two sides of size at least $D$ would each contain a red $K_s$. Thus $2(D-1)$ is the exact maximum for a monochromatic balanced cut.

## Unequal sizes

The same argument determines the attainable pairs of exponential side sizes. Suppose along some indices both $\ln n_i\ge c k$ for a fixed $c>0$, and the cut has $b=o(k)$ and $\epsilon=o(1)$. There is a $k$-avoider with every cross edge red whose two sides have sizes between $n_i e^{-o(k)}$ and $n_i$, respectively. Thus allowing such protocols gives exactly the same pairs of exponential rates as allowing a monochromatic cut.

To see this, extract the rectangle (2), exchanging color names if necessary. Each side has lost only $o(k)$ in its logarithm. Take $t$ as above, $\ell=-\ln(1-t)$, and set
$$
 h=2+\ln2+\ell+\sqrt{k^2\ln(4)\,\ell}=o(k).
$$
For any $u\in[1,k-1]$ one cannot have both $\ln(w_1/S)\ge h$ and $\ln(w_2/V)\ge h$. Indeed (3) with $d=\lceil u\ln(w_1)/\ln(w_2/V)\rceil$ would give
$$
 \ln(w_1/S)\le\ln(1+1/S)+\ell+u\ln(w_1)\ell/h < h.
$$
The strict inequality follows from $h>\ln2+\ell+\sqrt{k^2\ln(4)\ell}$ and $w_1<4^k$.

Let $r$ be the largest integer with $R(r,k)\le w_1 e^{-h}$. It lies in $[1,k-1]$ for sufficiently large $k$, since $R(1,k)=1$ and $w_1<R(k,k)$. By maximality, $R(r+1,k)>w_1e^{-h}$. By the impossibility just proved, $R(k-r,k)>w_2e^{-h}$. Each of these two Ramsey numbers minus one is therefore at least $\lfloor w_i e^{-h}\rfloor$ on its respective side. Take two extremal colorings at those orders, trim to those floors, and join them in red. Their red clique caps sum to $r+(k-r-1)=k-1$. Blue cliques are contained within one side. The rounding costs $o(1)$ in each logarithm because both $w_i e^{-h}$ grow exponentially.

## Consequences for the diagonal problem

Let $M_k=R(k,k)-1$. Along any index sequence, there exist balanced avoiders with $\ln(2n)=\ln M_k-o(k)$ and sublinear-information, vanishing-error prediction exactly when $\ln M_k-\ln R(\lceil k/2\rceil,k)=o(k)$. This follows in one direction from (1) and in the other from the red join.

Inequality (4) also applies to a fixed nonzero error. For example, on any sequence of balanced cuts with $\liminf n^{1/k}\ge3$, predicting 99% of the cross edges requires at least $0.074k$ expected bits for all sufficiently large $k$. To check the constants, let $a=\ln 3$, $A=\ln(3\sqrt3/2)-(43/400)e^{-1/2}$, and put $t=0.02$. Rearranging (4), using $s/k\to1/2$, gives the limiting lower bound
$$
 \frac{a-A-\sqrt{a[-\ln(0.98)]/2}}{2\ln2} > 0.0748
$$
in expected bits per $k$. Here $x-\sqrt{x[-\ln(0.98)]/2}$ increases for $x\ge a$ and information in nats is at most $\ln2$ times expected transcript length. This is conditional on the indicated side orders. It does not establish that there exist diagonal colorings of that size.

The missing step for Erdős #77 is control of the exponential order for unrestricted colorings, including those whose cut colors require substantial information. The numerical ceilings in this note apply only to the specified cut class. The finite incidence identity and its conditional counting inequality in (3) are formalized in Lean. The extraction, Ramsey deletion argument and asymptotic consequences are mathematical proofs in this note. [Lean declarations](RichCut.lean) · [Finite replay](verify_predictable_cuts.py) · [Three nearly monochromatic pairs](THREE_DENSE_BLOCKS.md)

## Why direct substitution in an extremal block has limited growth

There is a finite comparison on the lower side of (1). In a coloring of order $R(s,k)-1$ avoiding red $K_s$ and blue $K_k$, every vertex $v$ belongs to both a red $(s-1)$-clique and a blue $(k-1)$-clique. Otherwise append a twin of $v$ with its edge to $v$ in the missing clique's color. A new forbidden clique must contain both twins, and removing one would exhibit the missing clique through $v$.

Replace every base vertex by a nonempty fiber, and keep its edge colors between fibers. If the result avoids monochromatic $K_k$, every fiber is all red. A blue edge in the fiber over $v$ would extend along the blue $(k-1)$-clique through $v$. The red $(s-1)$-clique through $v$ then bounds the fiber's order by $k-s+1$. For $s=\lceil k/2\rceil$, this rules out any exponential enlargement by substitutions that retain all base vertices. It allows nonuniform fiber sizes.

For even $k=2m\ge4$ one obtains the finite lower bound
$$
 R(k,k)-1\ \ge\ 2\bigl(R(m,k)-1\bigr)+k-1 .
$$
Choose any blue $(k-1)$-clique in an extremal $(m,k)$-coloring. Give its vertices red fibers of size three and every other vertex a red fiber of size two. A red clique uses base vertices forming a red clique and meets at most one enlarged fiber. Its size is at most $2(m-1)+1=k-1$. Blue cliques use at most one vertex in every fiber and are bounded by the blue cap of the base. This inequality concerns the unrestricted diagonal order.
