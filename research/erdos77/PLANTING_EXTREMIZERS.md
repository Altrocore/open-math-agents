# Planting smaller Ramsey extremizers in a Spencer-order coloring

Put $M_j=R(j,j)-1$. Fix $0<c<\sqrt2/e$ and let $n=\lfloor ck2^{k/2}\rfloor$. For all sufficiently large $k$, any list of colorings that individually avoid monochromatic $K_{\lfloor k/4\rfloor}$, and whose total order is at most $n$, can be planted on disjoint induced blocks of one $k$-avoider of order $n$. In particular, each block may be any specified true extremizer of order $M_j$ with $j\le\lfloor k/4\rfloor$.

There is a larger range if one uses the off-diagonal upper bound of Gupta, Ndiaye, Norin and Wei. For every fixed
$$
\beta<\frac{\ln\sqrt2}{\ln4-0.14/e}=0.2596\ldots,
$$
the same conclusion holds for arbitrary prescribed colorings avoiding monochromatic $K_{\lfloor\beta k\rfloor}$. In this strict range the ambient order can also approach the Spencer leading constant at the near-endpoint order in the rooted local-lemma construction. The proofs preserve every internal edge of each block. [Gupta, Ndiaye, Norin and Wei, Theorem 1](https://arxiv.org/html/2407.19026v2#S1.Thmtheorem1) · [Rooted local-lemma criterion](ROBUST_SPENCER.md)

## A finite bound using rooted clique counts

Let $n>k>j\ge2$. Partition the vertices into prescribed blocks, using singleton blocks to fill any unused slots, with no monochromatic $K_j$ within any block. Complete the pairs between different blocks independently and fairly. Write $e_k=\binom{k}{2}$. For each block $B$, color $c'$, and vertex $v\in B$, let $C_s(B,v,c')$ count the $s$-cliques of that color in $B$ containing $v$. For $2\le s\le j-1$, put
$$
D_s=\max_{B,v,c'}\left(2^{\binom{s}{2}}(s-1)!C_s(B,v,c')\right)^{1/(s-1)},
\qquad D=\max_s D_s,
$$
taking $D=0$ if the range is empty. One may use separate maxima for each color. A sufficient condition for at least one $k$-avoiding completion is
$$
2e_k\binom{n-2}{k-2}2^{-e_k}
 \left(1+\frac{D}{n-k}\right)^{e_k}\le\frac14 .              \tag{1}
$$

To prove this, fix an unassigned pair $f$. Its vertices occupy positions 1 and 2 in a uniform ordered sample of $k$ vertices without replacement, with the remaining positions uniform from unused vertices. Partition the **positions** by the host blocks of the corresponding sampled vertices. The two anchor positions belong to different classes. For a fixed position partition $\pi$, consider the event that it is precisely the realized partition and all within-class edges have a prescribed color $c'$. If a class has size at least $j$, this event is impossible.

Expose the position classes one at a time. Start each anchored class at its anchor, whose vertex is already fixed. In an unanchored class expose one position freely as its first vertex. The class's concrete host block is now determined. To realize the given position partition and its internal colors, the remaining $s-1$ positions of a size-$s$ class must form an ordered extension of its first vertex to a $c'$-clique inside that block. There are at most $(s-1)!C_s(B,v,c')$ choices. The ordered sample for these positions is uniform over distinct unused vertices, with at least $(n-k)^{s-1}$ possibilities. The requirement that different classes use different host blocks can only reduce the number of valid assignments. This upper bound on each conditional completion probability holds after every choice of previously exposed vertices.

The probability weight of a feasible monochromatic event, relative to a fully unprescribed fair $k$-set in one color, is $2^{\sum_{A\in\pi}\binom{|A|}{2}}$. Multiplying the bounds across the classes, the contribution of any fixed $\pi$ to the expected relative weight is at most $(D/(n-k))^{k-|\pi|}$. Singleton classes have weight at most one. The anchors incur no loss of a power in this estimate, since no class contains both of them.

For partitions of rank $l=k-|\pi|$, select one canonical spanning tree in each position class. The union is an $l$-edge forest on the $k$ positions, whose components recover the partition, so this is an injection into the $l$-subsets of the $\binom{k}{2}$ possible position pairs. Summing over all partitions, even those incompatible with distinct anchors, gives total relative weight at most
$$
\sum_{l=0}^{e_k}\binom{e_k}{l}
 \left(\frac D{n-k}\right)^l
=\left(1+\frac D{n-k}\right)^{e_k}.
$$
The rank-zero summand is interpreted as one, including when $D=0$. Each feasible monochromatic event has a nonempty set of unassigned variables, since its support occupies at least two blocks. Its probability is $2^{-e_k}$ times its weight above. For both colors combined, the sum of event probabilities through an unassigned pair is therefore at most
$$
2\binom{n-2}{k-2}2^{-e_k}
 \left(1+\frac D{n-k}\right)^{e_k}.
$$
An event uses at most $e_k$ unassigned pairs. Condition (1) bounds the sum of its neighbors' probabilities by $1/4$, and bounds every individual event probability below $1/2$ because each has a variable. The asymmetric local lemma with weights twice the individual probabilities gives a completion. If every event is impossible, any completion works. [Details of the local-lemma criterion](ROBUST_SPENCER.md#local-lemma-criterion-for-weighted-rooted-probabilities)

In particular, $k^2D/(n-k)=o(1)$ gives the same rooted probability bound up to a factor $1+o(1)$ as the unprescribed fair coloring. For fixed $c<\sqrt2/e$, (1) also holds when $k^2D/(n-k)=o(k)$, since Stirling's bound gives an exponentially small leading factor and the last factor is then $\exp(o(k))$.

## Universal rooted bounds and the planting ranges

Inside a $j$-avoiding block, after exposing an $h$-vertex clique of the target color, its common neighbors of that color avoid a clique of size $j-h$ in that color and a clique of size $j$ in the opposite color. The next position thus has at most $R(j-h,j)-1$ choices. In the notation above,
$$
(s-1)!C_s(B,v,c')\le\prod_{h=1}^{s-1}\big(R(j-h,j)-1\big).
$$
This argument works for any specified first vertex. The exact rooted counts can improve the finite criterion for particular prescribed blocks.

The elementary binomial Ramsey bound gives
$$
R(j-h,j)\le \binom{2j-h-2}{j-h-1}\le
 2^{-h}\binom{2j-2}{j-1}.
$$
For the last inequality, each reduction of the smaller index in the binomial bound costs a factor at most $1/2$. The factors $2^{-h}$ cancel $2^{\binom{s}{2}}$ in the definition of $D_s$. Consequently $D\le \binom{2j-2}{j-1}$. For $j=\lfloor k/4\rfloor$ this gives $k^2D/(n-k)=O(\sqrt{k})$ by Stirling's bound. Hence (1) holds at any fixed $c<\sqrt2/e$, even at the exact fraction $1/4$. At this fraction one can also use $c_k=(\sqrt2/e)\exp(-k^{-1/3})$. Then the unprescribed factor in (1) is $O(k^{3/2}e^{-k^{2/3}})$, which absorbs $\exp(O(\sqrt{k}))$ from the blocks.

For the larger fraction, use the uniform estimate of Gupta, Ndiaye, Norin and Wei
$$
\ln R(j-h,j)\le j\big((1+x)\ln(1+x)-x\ln x+G(x)\big)+o(j),
\qquad x=(j-h)/j,
$$
where $G(x)=e^{-x}(-0.25x+0.03x^2+0.08x^3)$. Define
$$
F(x)=(1+x)\ln(1+x)-x\ln x+(1-x)\ln 2+G(x).
$$
This function is increasing on $[0,1]$. Indeed, the derivative of the first three terms is $\ln((1+x)/(2x))\ge (1-x)/(1+x)\ge (1-x)/2$ for $0<x\le1$. Also
$$
G'(x)=e^{-x}(-0.25+0.31x+0.21x^2-0.08x^3)\ge -0.25(1-x).
$$
To see the last inequality, the last two polynomial terms sum to a nonnegative quantity, and $-0.25+0.31x\ge-0.25(1-x)$. Multiplication by $e^{-x}\in(0,1]$ cannot worsen a negative lower bound. By continuity the maximum is at $x=1$, with $F(1)=\ln4-0.14/e$. Thus
$$
\ln R(j-h,j)\le jF(1)-h\ln 2+o(j)
$$
uniformly in $h$. Averaging this inequality over $h=1,\ldots,s-1$ again cancels the clique weight and gives $D\le\exp(jF(1)+o(j))$. For $j=\lfloor\beta k\rfloor$ in the stated strict range, $k^2D/(n-k)$ tends to zero exponentially. This proves the additional planting range at both host orders. [Uniform off-diagonal input](https://arxiv.org/html/2407.19026v2#S1.Thmtheorem1)

The conclusions concern induced copies of genuine smaller extremizers inside a constructed larger coloring. They supply no comparison with all true extremizers at the larger index, and the ambient order is at the classical lower-bound scale.

A simultaneous version places optimal blocks at proportional indices in one infinite coloring. The finite replay checks position partitions, both color weights and every cross-block anchor in a prescribed example. [Nested construction](NESTED_EXTREMAL_BLOCKS.md) · [Finite replay](verify_spencer_planting.py)
