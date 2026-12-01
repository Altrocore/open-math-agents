# A dimension bound for two-sided noise in ordered polarity samples

Independently at each of $N$ ordered positions, choose $a_i$ uniformly among the nonzero vectors of $V=\mathbb F_2^p$. Given $a_i$, choose $b_i\in V^*$ uniformly subject to $b_i(a_i)=1$. For $i<j$, give $ij$ a specified output color with probability $v_x$ when $x=b_j(a_i)$, independently conditional on all labels. Write
$$
s=\frac{v_0+v_1}{2},\qquad \lambda=\frac{|v_0-v_1|}{v_0+v_1}.
$$
The theorem below concerns a color with $s\ge1/2$. At least one output color qualifies under any common two-color channel. The rates and dimension may vary with $k$. [Underlying ordered model in Bradač, Section 3](https://arxiv.org/html/2605.28793v3#S3)

**Theorem.** Suppose $\lambda>0$ and
$$
\Delta=p-k\log_2(1+\lambda)\ge6\log_2 k .
$$
If $N/(k^2 s^{-(k-1)/2})\to\infty$, the output contains a clique of size $k$ in the specified color with probability tending to one. In particular this holds when $N\ge2^{(1/2+\varepsilon)k}$ for fixed $\varepsilon>0$. The case $\lambda=0$ has independent edges of density $s$ and needs only the same condition on $N$. For a fixed nontrivial channel with $\lambda<1$, the dimension bound can be strictly below $k$.

## Weighted dependencies in one clique

Put $\tau=2^{-\Delta/3}$. For a list $A=(w_i)_{i\in I}$ of vectors or covectors, define
$$
Z(A)=\sum_{\substack{\varnothing\ne J\subseteq I\\\sum_{j\in J}w_j=0}}\lambda^{|J|}.
$$
Call the list good if $Z(A)\le\lambda\tau$. Goodness passes to every sublist. Call a specified $k$-set certified if it is a clique in the output color and its two lists of labels are good.

For independent uniform nonzero vectors, conditioning on all but one vector of a nonempty subset bounds the probability that the sum is zero by $(2^p-1)^{-1}$. Thus for the first-coordinate list on a prescribed $k$-set,
$$
\mathbb E Z(a)\le \frac{(1+\lambda)^k-1}{2^p-1}
\le 2k\lambda\,2^{-\Delta}.
$$
The list is good with probability $1-o(1)$ by Markov's inequality, uniformly in $\lambda$.

Write the edge weight as $s[1+\sigma\lambda(-1)^{b_j(a_i)}]$ for $\sigma\in\{-1,1\}$. Given any good first-coordinate list, expand the product of the $j-1$ incoming weights and average over $b_j$ subject to $b_j(a_j)=1$. A character indexed by a sum of earlier vectors averages to $1$ if that sum is zero, to $-1$ if it equals $a_j$, and to zero otherwise. The nonconstant contribution after removing $s^{j-1}$ is bounded in absolute value by
$$
Z(a)+\lambda^{-1}Z(a)\le2\tau.
$$
For the second term adjoin $j$ to each subset whose sum equals $a_j$. This makes a nonempty zero-sum subset and accounts for the extra factor $\lambda$. The same argument applies to any earlier sublist as long as it and the current vector form a good list.

Conditional on good first coordinates and on all the output clique edges succeeding, the covectors remain independent. The conditional atom probability for $b_i$ is at most
$$
\frac{2^{1-p}(1+\lambda)^{i-1}}{1-2\tau}
$$
by the incoming-weight bound and the largest possible product of $i-1$ normalized factors. For a nonempty set of indices with minimum $i$, condition on all of its other covectors. The displayed atom bound controls the chance that the sum is zero. Summing all such sets gives a factor $\lambda(1+\lambda)^{k-i}$ for each $i$. Consequently
$$
\mathbb E[Z(b)\mid a,\text{clique}]
\le \frac{2^{1-p}k\lambda(1+\lambda)^{k-1}}{1-2\tau}
=O(k\lambda 2^{-\Delta}).
$$
Markov's inequality again gives goodness with probability $1-o(1)$. Since $k\tau=o(1)$, the probability that the prescribed set is certified is $(1+o(1))s^{\binom k2}$.

## Two overlapping cliques

Fix all labels of one certified set, and consider a second proposed set sharing $j$ vertices. Expose its unshared labels in forward order. For a new first coordinate, average the product of the weights to the $f$ later shared covectors. Averaging over all of $V$ gives at most $s^f(1+Z(b_{\rm shared}))$ by the character expansion. Restricting to nonzero first vectors costs a factor at most $(1-2^{-p})^{-1}$.

Discard any new first coordinate that makes the exposed list fail goodness, since it cannot appear in a certified completion. On every remaining choice, the incoming-weight bound controls the $d$ pairs to preceding vertices by $s^d(1+2\tau)$. This bound holds for each allowed first coordinate, so the earlier weighting by its outgoing edges does not affect it. Iterating these conditional bounds backwards over the remaining exposures is valid because they are uniform over every previously exposed good prefix. All noise trials on pairs with at least one new endpoint are independent conditional on the labels. Each such pair is charged once in this exposure, while the shared pairs already have the output color. Thus the conditional probability of certification is at most
$$
(1+o(1))s^{\binom k2-\binom j2}
$$
uniformly in the fixed witness and shared positions. The error follows from $k\tau+k2^{-p}=o(1)$.

For two uniform $k$-sets the probability of an overlap of at least $j$ is at most $(k^2/N)^j$. Disjoint pairs give independent events. The normalized variance of the certified count is at most
$$
(1+o(1))\sum_{j=1}^k (k^2/N)^j s^{-\binom j2}
\le (1+o(1))\sum_{j=1}^k (k^2s^{-(k-1)/2}/N)^j=o(1).
$$
Chebyshev's inequality proves the result.

This proves a probability bound for the independent-label model at the prescribed finite dimensions and channel rates. The proof leaves dimensions below the displayed threshold unaccounted for in general. The one-sided channel has a separate argument covering all dimensions. [One-sided noise](NOISY_ORDERED_POLARITY.md)

## Every channel near the diagonal

For fixed $\varepsilon>0$ let $\varepsilon_0=\min(\varepsilon,1)$ and $\eta=\varepsilon_0/32$. For every channel, the output contains a monochromatic $K_k$ with probability tending to one uniformly for $p\ge(1-\eta)k$ and $N\ge2^{(1/2+\varepsilon)k}$. This includes $p=k-1$. If $p\ge\lceil(1+\eta)k\rceil$, the dimension theorem applies directly since $1+\lambda\le2$.

In the remaining range let $d=\lceil(1+\eta)k\rceil-p$, so $1\le d\le 2\eta k+1$, and put $t=k-2d$. We first choose a target output color with $s\ge1/2$. If $v_1<2^{-\varepsilon_0 k/4}$, switch to the other output color and use $v_0,v_1,s$ for its rates. After this choice, $v_1\ge2^{-\varepsilon_0 k/4}$ and $s\ge(1-2^{-\varepsilon_0 k/4})/2$. Let $h\in\{0,1\}$ maximize $v_h$, so $v_h\ge s$.

Reserve $2d+1$ consecutive bins of size $\lfloor N/(2d+1)\rfloor$. Use two bins for each step of the [birthday construction](NOISY_ORDERED_POLARITY.md#large-dimensions-and-the-birthday-step). At step $r$ the earlier $2r$ chosen first vectors span $W$ of rank $r$. For $h=0$, keep $a\notin W$ and $b|_W=0$. For $h=1$, fix nonzero $z$, keep $a\notin W$ with $z(a)=1$ and $(b+z)|_W=0$. All input bits to the earlier vertices equal $h$. Also require all $2r$ output edges to them to have the target color. Conditional on the earlier choices, each new vertex qualifies independently with probability at least $2^{-r}v_h^{2r}/4\ge 2^{-3r}/8$ for large $k$. Thus both bins supply at least $N2^{-3r}/O(k)$ qualifying vertices with exponentially high probability. The extra output filter has constant probability given any eligible label and leaves the projected label law unchanged.

The qualifying first projections in each bin are uniform on the same support of size at most $2^{p-r}$. A pair with equal projections has internal input bit one in both constructions. Require that its output also has the target color, with probability $v_1$. The pair count has variance at most its mean by pairwise independence. The mean is at least
$$
2^{(1+2\varepsilon_0)k-p-5r-\varepsilon_0 k/4-O(\log k)}.
$$
Since $p+5r\le\lceil(1+\eta)k\rceil+4d\le (1+9\eta)k+5$, this grows exponentially uniformly throughout. Choose one successful pair per step. Its first vectors increase the span rank by exactly one. Only edges to the selected prefix and within the current two bins have been inspected, so fresh bins have the stated conditional law.

In the last bin filter against the full prefix as above. The qualifying sample has order $U$ with $\log_2 U\ge (1/2+\varepsilon_0)k-3d-O(\log k)\ge t/2+(\varepsilon_0-4\eta)k-O(\log k)$ with high probability. Its projected dimension $P=p-d$ satisfies $P-t\ge\eta k$. For $h=0$ its covectors have diagonal one. For $h=1$ use the shifted covectors, which have diagonal zero, and interchange the input rates. All internal output coins are fresh. The character calculation above applies also at diagonal zero, where both surviving affine characters have sign $+1$; the conditional atom bound is identical. The proof only requires $U/(t^2 s^{-(t-1)/2})\to\infty$ and $P-t\log_2(1+\lambda)\ge6\log_2 t$, both of which hold here, including after the possible output-color switch. For $\lambda=0$ use the independent-edge estimate directly. The $t$-clique so obtained joins the entire $2d$-vertex prefix in the target output color.

An [all-dimension first-moment bound](POLARITY_CHANNEL_FIRST_MOMENT.md) applies even where neither of the two probability arguments above establishes a typical clique. An [exact enumeration](verify_polarity.py) checks the one-row character identity in dimension three.
