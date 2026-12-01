# Communication required between large blocks of a Ramsey coloring

Fix $a,C>0$. There are $\epsilon,\kappa>0$ and an integer $m$, depending only on $a,C$, with the following property for all sufficiently large integers $k$. Suppose a red–blue complete graph avoids a monochromatic $K_{\lceil Ck\rceil}$ and contains $B$ disjoint vertex sets $V_1,\ldots,V_B$, each of size at least $e^{ak}$.

On block pair $ij$, two parties receive independent uniform vertices from $V_i,V_j$ and must predict the color of their connecting edge. They know the coloring and the block indices. They may use interactive bit protocols, public coins independent of the inputs, and independent private coins. The predicted color is a function of the public coins and transcript. Write $R$ for the public coins, $T$ for the transcript, and measure external information $I((X_i,X_j);T\mid R)$ in natural logarithms.

Call a pair hard if every such protocol with average error at most $\epsilon$ has external information at least $\kappa k$. If $B=(m-1)q+s$ with $0\le s<m-1$, then the number of hard pairs is at least
$$
(m-1-s)\binom q2+s\binom{q+1}2.
$$
In particular, if $B\ge m$ there is a hard pair, and as $B$ tends to infinity the fraction of hard pairs has lower limit at least $1/(m-1)$. Every protocol on a hard pair with error at most $\epsilon$ uses at least $\kappa k/\ln 2$ expected bits.

## Constants from the density theorem

Put $\ell=\lfloor e^{ak/2}\rfloor$. For large $k$, any induced subgraph on at least $\ell$ vertices has both color densities at least a constant $\eta>0$ depending only on $a,C$. Indeed, its largest homogeneous set has fewer than $\lceil Ck\rceil$ vertices, which is at most $(3(C+1)/a)\ln \ell$ for large $k$. Apply the Erdős–Szemerédi density theorem with this fixed Ramsey constant. Take $\eta<1/2$, choose an integer $r\ge4/\eta$, put $m=R(r,r)$, and let $J=\binom m2$. We use
$$
\epsilon=\frac{\eta}{64J},\qquad \kappa=\frac{a}{128J}.
$$
[Erdős and Szemerédi, *On a Ramsey type theorem*, Theorem 2](https://combinatorica.hu/~p_erdos/1972-08.pdf)

## One transcript for all pairs in a proposed cheap clique

Suppose $m$ blocks have no hard pair. Choose a protocol on each of their $J$ pairs with error at most $\epsilon$ and external information less than $\kappa k$. Sample one independent uniform input $X_i\in V_i$ per block, and run all the chosen protocols with fresh independent coins per pair. Let $\mathbf X=(X_i)_i$, let $\mathbf R$ contain all public coins, and let $\mathbf T=(T_{ij})_{i<j}$.

Conditional on $\mathbf X,\mathbf R$, the pair transcripts are independent. By the mutual information chain rule,
$$
I(\mathbf X;\mathbf T\mid\mathbf R)
\le \sum_{i<j} I(\mathbf X;T_{ij}\mid\mathbf R)
=\sum_{i<j}I((X_i,X_j);T_{ij}\mid R_{ij})
<J\kappa k.
$$
For the inequality, the chain rule bounds the information of each transcript given its predecessors by its information without the predecessors. Their conditional mutual information given $\mathbf X,\mathbf R$ is zero. The equality uses that each transcript depends only on its own inputs and coins.

Fix the public coins and any transcript of a pair with positive probability. Its probability given endpoint inputs $x_i,x_j$ is $f_{ij}(x_i)g_{ij}(x_j)$ for nonnegative functions $f_{ij},g_{ij}$. To see this, treat each party's input and private tape together as its deterministic input. For a specified transcript, the constraints on all outgoing messages at either party involve only that party's local input and tape once the incoming messages are fixed. Independent tapes give the product after averaging. Thus even with private coins, the joint likelihood of a transcript vector factors by block. Since the input law is a product of uniform laws $U_i$, the joint posterior is also a product $\prod_i Q_i$. [Bar-Yossef, Jayram, Kumar and Sivakumar, *An information statistics approach to data stream and communication complexity*, Lemma 6.7](https://doi.org/10.1016/j.jcss.2003.11.006)

By additivity of relative entropy for products, the expected sum of the $D(Q_i\Vert U_i)$ is exactly $I(\mathbf X;\mathbf T\mid\mathbf R)$. Write $e_{ij}$ for the conditional error on pair $ij$ at the observed public coins and transcript vector. The predicted color for $ij$ is now fixed, and $\mathbb E\sum_{i<j}e_{ij}\le J\epsilon$ by total expectation.

## Uniform sets from the product posterior

For a distribution on $n$ points, sort the masses as $p_1\ge\cdots\ge p_n$ and put $p_{n+1}=0$. Write $w_s=s(p_s-p_{s+1})$ for $1\le s\le n$. The weights sum to one, and the distribution is a mixture with weights $w_s$ of the uniforms on the first $s$ points. The mass of point $i$ is $\sum_{s\ge i}w_s/s=p_i$.

Write $h_n=\sum_{i=1}^n1/i$. Nonnegativity of relative entropy to the comparison distribution with mass $1/(i h_n)$ at point $i$ shows that
$$
H(p)\le\sum_i p_i\ln i + \ln h_n
\le\sum_s w_s\ln s + \ln h_n .
$$
The second inequality holds since $\ln i\le\ln s$ on the first $s$ points. Thus the mixture represents the distribution by uniform subsets with expected logarithmic shrinkage at most $D(p\Vert U)+\ln h_n$, where $U$ is uniform on all $n$ points.

Independently choose such a uniform subset $S_i$ from each posterior mixture, given the whole transcript and the public coins. Conditional on this transcript, averaging the error on $S_i\times S_j$ over the subset choices gives exactly $e_{ij}$. All block sizes $n_i=|V_i|$ are at most $4^{\lceil Ck\rceil}$ by the elementary diagonal Ramsey bound. Hence $\sum_i\ln h_{n_i}=O_{a,C,m}(\ln k)$. Averaging over transcripts and subsets gives
$$
\mathbb E\sum_i\ln(n_i/|S_i|)\le J\kappa k+O_{a,C,m}(\ln k),
\qquad
\mathbb E\sum_{i<j}\operatorname{err}(S_i,S_j)\le J\epsilon.
$$
Here $\operatorname{err}(S_i,S_j)$ is the density of edges disagreeing with that pair's prediction. For large $k$, the first right side is at most $2J\kappa k$. Two applications of Markov's inequality give an outcome with
$$
\sum_i\ln(n_i/|S_i|)\le 8J\kappa k=\frac{ak}{16},
\qquad
\sum_{i<j}\operatorname{err}(S_i,S_j)\le4J\epsilon=\frac{\eta}{16}.
$$
All shrinkages are nonnegative, so all $|S_i|\ge e^{15ak/16}\ge\ell$. The graph on the $m$ blocks with the fixed predicted colors has a homogeneous $r$-set. On those $r$ blocks, trim each $S_i$ independently and uniformly to an $\ell$-subset. The expected density of disagreeing edges on each selected pair is unchanged. There is therefore a choice of the trimmed sets for which the sum of the selected pair errors is at most $\eta/16$.

In the union of the trimmed sets, the proportion of edges internal to the sets is $r\binom{\ell}{2}/\binom{r\ell}{2}\le1/r$. The predicted color is constant on all cross pairs between selected blocks. Their equal sizes make the overall cross-error fraction the average of the individual pair errors, which is at most $\eta/16$. The union therefore has density at most $1/r+\eta/16<\eta$ in the color opposite to the prediction. This contradicts the density theorem on the union of size $r\ell$.

## Counting hard pairs and measuring communication

The graph of pairs that are not hard has no $K_m$. By Turán's theorem its maximum possible number of edges is that of the balanced complete $(m-1)$-partite graph on the $B$ block indices. Subtracting that bound from $\binom B2$ gives the stated exact finite bound.

In the standard bit model the terminating transcripts for fixed public coins are leaves of a binary protocol tree. They form a prefix-free family, so their entropy is at most $\ln 2$ times their mean length. External information is at most this conditional entropy. This proves the expected communication bound. If one party's output also depends on its own local input or private tape, appending that output as a final bit makes it transcript-determined. On a hard pair this convention gives the expected-bit lower bound $\kappa k/\ln2-1$ for protocols with local output.

There is also a tail consequence. For transcript-determined protocols on a hard pair and error at most $\epsilon/2$, put $u=\lfloor \kappa k/(2\ln2)\rfloor$. If the probability of more than $u$ bits were at most $\epsilon/2$, truncating at $u$ bits and predicting a fixed default color at unfinished nodes would give a protocol with error at most $\epsilon$ and at most $u$ bits. This contradicts hardness. Therefore linear communication is needed with probability at least $\epsilon/2$.

## Application to graph products

Consider a proposed product construction with many large fibers and a claimed additive clique cap. For example, two $K_k$-avoiders of order at least $e^{ak}$ can supply the block labels and the vertices in each block of a grid. If the resulting grid avoids $K_{\lceil Ck\rceil}$ for a fixed $C$, then a positive fraction of fiber pairs must have the information lower bound above. The theorem also applies if some cells were deleted, provided the remaining blocks still have the required order.

In particular, cross-fiber colors cannot all be predicted with error $o(1)$ by rules that exchange $o(k)$ bits on independent uniform inputs. A fixed color for each block pair requires zero communication. A rule using a fixed number of local labels per endpoint requires at most the bits used to exchange those labels. These rules may use the complete input graphs and the pair's block indices as public data. The conclusion concerns their information about the sampled endpoints. It leaves open products whose cross-fiber color requires linear information, and it gives no new bound on the unrestricted diagonal Ramsey root.
