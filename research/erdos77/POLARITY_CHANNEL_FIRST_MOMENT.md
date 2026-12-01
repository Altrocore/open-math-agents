# A first-moment obstruction for independent noise on ordered polarity graphs

Use the ordered binary polarity law in dimension $p\ge1$. At each vertex choose $a$ uniformly nonzero and then $b$ uniformly subject to $b(a)=1$. Labels are independent across vertices. An edge $ij$ with $i<j$ is originally red if $b_j(a_i)=0$, and otherwise blue. Pass each edge independently through the same binary channel. Its probabilities of outputting red on an original red or blue edge are $u$ and $v$, respectively. These probabilities can depend on $k$ and $p$.

**Theorem.** For every $k\ge2$, every $p\ge1$ and every such channel, the probability that a specified $k$-set is monochromatic after the channel is at least
$$
2^{-\binom{k}{2}-3k^{3/2}\log_2 k}.
$$
In particular, at $N\ge2^{(1/2+\varepsilon)k}$ for any fixed $\varepsilon>0$, the expected number of monochromatic $K_k$'s divided by $N$ tends to infinity. Deleting one vertex per expected forbidden clique therefore cannot establish a larger diagonal Ramsey base by this direct alteration. This is a bound on the expectation. The high-probability result for one-sided noise is separate. [One-sided polarity noise](NOISY_ORDERED_POLARITY.md)

## A linear averaging identity

Swapping the two output colors replaces $(u,v)$ by $(1-u,1-v)$, so assume $u\ge v$. For nonnegative $A\ge B$ with $A+B>0$, set $r=(A+B)/2$ and $\rho=(A-B)/(A+B)$. The success weight of a bit $x\in\mathbb F_2$ is $r(1+\rho(-1)^x)$, with weight $A$ at zero and $B$ at one. For a uniform vector $X$ on any linear subspace of $\mathbb F_2^h$, expansion gives
$$
\mathbb E\prod_{i=1}^h r(1+\rho(-1)^{X_i})\ge r^h .
$$
Indeed, the average of a character on a linear subspace is one if its restriction to the subspace is trivial and zero otherwise. All its coefficients in this expansion are nonnegative, including the coefficient one from the constant term. If $A=B=0$, the same inequality holds directly, taking an empty product to be one.

## Blue output

Fix a nonzero functional $z$ and require $z(a_i)=1$ for all $k$ first labels. The cost in probability is at most $2^k$. Write $w_i=b_i+z$, so $w_i(a_i)=0$. On edges from earlier vertices the original blue condition is $w_i(a_j)=0$. Given the first labels, the corresponding vector of bits into each receiver is uniform on a linear subspace, since $w_i$ is uniform on the annihilator of its own first label. These bits have final blue probabilities $1-v$ at zero and $1-u$ at one. They meet the hypotheses of the averaging identity. The receiver functionals and channel decisions at distinct receivers are independent conditional on the first labels. Therefore
$$
\Pr(\text{all output blue})\ge2^{-k}\left(\frac{2-u-v}{2}\right)^{\binom k2}.
$$

This suffices whenever $(2-u-v)/2\ge1/2$. It also suffices if $v<1/k$, even when the red output is favored on an independent fair input bit. Indeed, $u\le1$ gives $(2-u-v)/2\ge (1-1/k)/2$. The extra loss in base-two logarithms is at most $k+\binom{k}{2}(3/k)$, using $-\log_2(1-1/k)\le3/k$ for $k\ge2$.

## Red output and the dimension cutoff

Put $\ell=\lceil\sqrt{k}\rceil$. If $p\le\ell$, require every first vector to equal one fixed nonzero vector. This costs at most $2^{pk}$ in probability. All the original edges are then blue. The independently sampled channel outputs on those edges have some color of probability at least $1/2$. This proves the required bound, since $pk\le2k^{3/2}$.

It remains to treat $p>\ell$, $v\ge1/k$ and $(u+v)/2\ge1/2$. Partition the $k$ positions into $d=\lceil k/\ell\rceil$ packets of size at most $\ell$. Reserve $d$ vector coordinates, possible since $d\le\ell<p$. In packet $g$ require the first labels on these coordinates to equal the unit vector $e_g$. For each label this has probability $2^{p-d}/(2^p-1)\ge2^{-d}$ because the prescribed unit vector already ensures a nonzero label.

Fix the first labels subject to these packet requirements. For any receiver $i$, its own first vector is outside the span of the earlier vectors from other packets: coordinate $g$ is one for its own packet and zero for all those other vectors. Conditional on the diagonal equation $b_i(a_i)=1$, the restriction of $b_i$ to that span is therefore uniform on its dual. It follows that its dots to the earlier vertices outside its packet are uniform on a linear subspace. The final red weights on these dots are $u$ at zero and $v$ at one. The averaging identity gives a factor of at least $((u+v)/2)^h\ge 2^{-h}$ for the $h$ edges in question. Every incoming edge from the same packet has final red probability at least $v\ge1/k$, uniformly in the receiver's functional. Independence of channel decisions lets us multiply this lower bound for the same-packet edges before averaging the different-packet weights. Multiplying over the receivers gives
$$
\Pr(\text{all output red})
\ge 2^{-dk}2^{-\binom{k}{2}} k^{-k(\ell-1)/2}.
$$
There are at most $k(\ell-1)/2$ edges inside packets, and we have charged these at least $1/k$ rather than trying to control their original dots. The logarithmic loss is bounded by $2k^{3/2}+\tfrac12 k^{3/2}\log_2 k$, hence by the claimed $3k^{3/2}\log_2 k$. None of these constants depend on the channel or dimension.

## Consequence for direct alteration

Every specified $k$-set has the same ordered label law. By linearity of expectation the expected monochromatic clique count is at least
$$
\binom Nk 2^{-\binom{k}{2}-3k^{3/2}\log_2 k}.
$$
When $N\ge2^{(1/2+\varepsilon)k}$, the logarithm to base two of this lower bound divided by $N$ is at least $\varepsilon k(k-1)-O(k^{3/2}\log k)$. Thus it tends to infinity. The estimate leaves open constructions using rare label samples or deleting a set that hits many overlapping cliques at once.

A [two-sided probability estimate](NOISY_POLARITY_CHANNEL.md) treats sufficiently large dimensions, including the critical dimension one below the forbidden clique size.
