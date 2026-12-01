# A large induced core with hard partition cuts

Fix $a>0$ and $0<\beta<1$. All logarithms are natural. Let $\epsilon_0,\kappa_0>0$ and $m$ be the constants of the block communication theorem with size exponent $a\beta$ and forbidden clique parameter $C=1$. Set
$$
J=\binom m2,qquad
c=\frac1{4(m-1)},\qquad
\epsilon_*=c\epsilon_0,\qquad
\kappa_*=c\kappa_0.
$$
With the block theorem's displayed choices, these are $\epsilon_*=\eta/(256J(m-1))$ and $\kappa_*=a\beta/(512J(m-1))$, where $\eta$ is its density constant for size exponent $a\beta$ and $C=1$.

**Theorem.** For all sufficiently large $k$, every red-blue coloring on $n\ge e^{ak}$ vertices that avoids a monochromatic $K_k$ has an induced vertex set $U$ with $|U|>cn$ and the following property. For every partition $U=X\sqcup Y$ with $|X|,|Y|\ge\lceil n^\beta\rceil$, a protocol that predicts the color of the connecting edge on independent uniform inputs from $X$ and $Y$ with error at most $\epsilon_*$ has external information at least $\kappa_*k$. External information is conditional on the public coins, which are independent of the inputs. Predictions are determined by the transcript and the public coins, as in the block theorem. [Block communication theorem](BLOCK_COMMUNICATION.md)

## Averaging over terminal leaves

Recursively split any current set in the following way whenever possible. Partition it into two children of sizes at least $\lceil n^\beta\rceil$ and store a protocol on this cut with error at most $\epsilon_*$ and external information strictly less than $\kappa_*k$. Continue until no such split is possible. This is a finite binary tree. For sufficiently large $n$ the root has size at least $\lceil n^\beta\rceil$, so all terminal leaves have size at least $\lceil n^\beta\rceil\ge e^{a\beta k}$, including the root if there was no split.

Fix two distinct terminal leaves. Their lowest common ancestor has a stored protocol with one leaf in each child. Run the same protocol with inputs uniform on the two leaves and with the same coin laws, swapping party roles when the leaves are given in the opposite order.

To bound the costs on leaf pairs, draw an ordered pair of independent uniform vertices from the entire graph. Condition on the event that its first endpoint is in one specified child of an internal node and its second endpoint is in the other child. Its input law is then the product of the uniform laws on those children. Let $Z$ be the ordered pair of its terminal leaf labels, let $D$ denote its full pair of endpoint inputs, and let $P,T$ denote the public coins and protocol transcript at this node. Under the conditioned input law, $Z$ is a function of $D$, so
$$
I(D;T\mid P)=I(Z;T\mid P)+I(D;T\mid P,Z).
$$
The second term is the average, over leaf pairs, of the external information of the restricted protocols. The analogous average of their errors equals the original error by total expectation. This holds in either orientation.

For distinct leaves, the ancestor and orientation events partition the ordered input pairs. Weight each event by its probability under the full uniform draw. The total weighted restricted information on distinct leaf pairs is at most $\kappa_* k$, and the total weighted error is at most $\epsilon_*$. By Markov's inequality the probability that a pair has distinct labels but its restricted protocol has external information at least $\kappa_0 k$ or error greater than $\epsilon_0$ is at most
$$
\frac{\kappa_*}{\kappa_0}
+\frac{\epsilon_*}{\epsilon_0}
=2c.
$$

Form an auxiliary graph on the original $n$ vertices by joining two vertices precisely when they belong to distinct leaves and the restricted protocol for that leaf pair has error at most $\epsilon_0$ and information less than $\kappa_0 k$. A $K_m$ in this graph would use $m$ distinct leaves, violating the block communication theorem. By Turán's theorem, an ordered pair of independent uniform vertices is an edge with probability at most $1-1/(m-1)$. Here an equal pair of vertices counts as a nonedge.

Suppose all terminal leaves had size at most $cn$. If the leaf mass fractions are $p_1,p_2,\ldots$, the chance that an independent uniform pair has equal leaf labels is $\sum_i p_i^2\le\max_i p_i\le c$. Combining this with the bound on protocol failures, an ordered uniform pair fails to be an auxiliary edge with probability at most $3c<1/(m-1)$, a contradiction.

A terminal leaf of size greater than $cn$ must therefore exist. By the stopping condition it has the required hardness. In integer terms the bound gives at least $\lfloor cn\rfloor+1$ vertices.

## Intrinsic size thresholds and Ramsey orders

The theorem's size threshold uses the original graph order $n$. For an intrinsic threshold $\lceil |U|^\alpha\rceil$ with fixed $0<\alpha<1$, run the theorem with any fixed $0<\beta<\alpha$, for example $\beta=\alpha/2$. Then $|U|>cn$ implies $|U|^\alpha>c^\alpha n^\alpha\ge n^\beta$ for large $n$. Thus every partition satisfying the intrinsic threshold also satisfies the theorem's host-based threshold.

Write $M_k=R(k,k)-1$, and take any fixed $a<(\log 2)/2$ with $a>0$. The elementary random-coloring lower bound gives $M_k\ge e^{ak}$ for all sufficiently large $k$. Fix $\alpha$, choose $\beta<\alpha$ as above, and let $M_k^{\mathrm{cut}}$ be the largest order of a $K_k$-avoiding coloring in both colors such that every partition with side sizes at least the ceiling of the $\alpha$-power of its own order satisfies the $\epsilon_*,\kappa_*$ information bound. Applying the theorem to an $M_k$-vertex extremizer gives
$$
\lfloor cM_k\rfloor+1\le M_k^{\mathrm{cut}}\le M_k.
$$
In particular the normalized log orders differ by at most $\log(4(m-1))/k$. This class has the same lower and upper exponential rates as the unrestricted class.

On each cut covered by the theorem, any transcript-determined protocol with error at most $\epsilon_*/2$ sends more than $\lfloor\kappa_* k/(2\log 2)\rfloor$ bits with probability greater than $\epsilon_*/2$. Otherwise truncation at that bit budget, with a fixed color prediction on unfinished runs, has error at most $\epsilon_*$ and external information at most $\kappa_*k/2$ by the prefix-free entropy bound. This would contradict hardness. The theorem concerns partition cuts of the chosen induced set. Disjoint sets that leave a remainder do not give a cut of that set.

## Counting cuts with little information and small error

Fix $a>0$ and consider any monochromatic-$K_k$-avoiding coloring on $n\ge e^{ak}$ vertices. Use the core theorem with order exponent $2a/3$ and intrinsic side-size threshold $\lceil\sqrt{|U|}\rceil$, choosing any fixed $\beta<1/2$ as above. Denote its constants by $c,\epsilon_*,\kappa_*$. Fix budgets $b,\varepsilon\ge0$. Call an ordered bipartition $X\sqcup Y$ with both sides nonempty predictable at these budgets if a protocol on independent uniform inputs from $X,Y$ has external information at most $b$ and error at most $\varepsilon$. Put
$$
\theta=\frac{b}{\kappa_*k}+\frac{\varepsilon}{\epsilon_*},
\qquad
r=\left\lceil\max\{n\sqrt\theta,n^{2/3}\}\right\rceil .
$$

Construct one partition of the vertex set, independent of the proposed cuts, by extracting a hard core from the remaining induced coloring while its order exceeds $r$. At each extraction the remaining order is at least $n^{2/3}\ge e^{(2a/3)k}$, so the theorem applies for sufficiently large $k$. If the extracted cores are $U_1,\ldots,U_q$ in order, then $|U_i|>cr$ and $|U_i|\le n(1-c)^{i-1}$. The remainder has size at most $r$, and
$$
q\le \left\lceil
\frac{\max\{0,\log(n/r)\}}{-\log(1-c)}
\right\rceil=O_c(\log n).
$$
When $r\ge n$ the construction takes no cores.

Fix any predictable cut and one protocol witnessing its budgets. Write $x_i=|X\cap U_i|$ and $y_i=|Y\cap U_i|$. For each core split with $x_i,y_i\ge\lceil\sqrt{|U_i|}\rceil$, the restricted protocol has information at least $\kappa_* k$ or error greater than $\epsilon_*$. The probability of conditioning on this restriction under the original input law is
$$
P_i=\frac{x_i y_i}{|X||Y|}.
$$
Condition on the ordered pair of partition labels of the input vertices, including the remainder as a label. The chain rule bounds the average conditional information by the original information $b$, since the labels are functions of the inputs. The average conditional error equals the original error, which is at most $\varepsilon$. The events for the two endpoints to lie in a given core are disjoint. It follows that $\sum_i P_i\le\theta$ over the core splits to which hardness applies.

The total minority-side size in those cores is at most
$$
\sum_i\min(x_i,y_i)
\le\sum_i\frac{2x_i y_i}{|U_i|}
\le\frac{2\theta |X||Y|}{cr}
\le\frac{\theta n^2}{2cr}.
$$
In every other core the minority has fewer than $\lceil\sqrt{|U_i|}\rceil$ vertices, and their total is at most $\sum_i\sqrt{|U_i|}\le\sqrt n/(1-\sqrt{1-c})$. For a single cut these estimates already bound its disagreement with the assignment that puts each core on its majority side. The encoding below is needed only to count cuts.

To count all cuts at once, use one bit per core to encode the side containing its majority, with a fixed convention for ties. Use a fixed default side for the remainder. An exceptional vertex is one whose side differs from the assigned side, and its label suffices to correct the assignment. The number of exceptions is at most
$$
D=\min\left\{n,\left\lfloor r+\frac{\theta n^2}{2cr}
    +\frac{\sqrt n}{1-\sqrt{1-c}}\right\rfloor\right\}.
$$
Thus the number of predictable ordered bipartitions is at most
$$
\min\left\{2^n,\ 2^q\sum_{j=0}^{D}\binom nj\right\}.
$$
This bound also covers large budgets by the trivial term. When $\theta=o(1)$, one has $D=O_c(n\sqrt\theta+n^{2/3})=o(n)$ and $q=O_c(\log n)$. In particular the number is $\exp(o(n))$ for every sequence with $b=o(k)$ and $\varepsilon=o(1)$, uniformly over the coloring and its order. More quantitatively, when $D\le n/2$ the logarithm of the count is at most $q\log 2+nH(D/n)$, where $H(t)=-t\log t-(1-t)\log(1-t)$ with the continuous endpoint values. There are $\binom{n}{\lfloor n/2\rfloor}\ge 2^n/(n+1)$ ordered choices with $|X|=\lfloor n/2\rfloor$. A uniform cut among these is predictable with probability at most $\exp[-(\log 2-o(1))n]$ under the vanishing-budget hypotheses.
