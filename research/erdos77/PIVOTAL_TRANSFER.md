# Pivotal probabilities across Ramsey thresholds

Put $M_k=R(k,k)-1$. For $2\le n\le M_k$, let $\delta_k(n)$ be the probability that flipping a uniformly chosen edge of a uniform labeled red–blue coloring avoiding monochromatic $K_k$ creates a monochromatic $K_k$. These bounds concern the uniform law at each specified order, including the true extremal order.

## One vertex

For every $2\le n\le M_k$ and $k\ge3$,
$$
\delta_k(n)\ \ge\ \left[1-\frac{2M_{k-1}}{n-1}\right]_+ .
\tag{1}
$$

Fix a vertex and condition on the coloring away from it. Its admissible stars are uniform on a nonempty binary cube family $\mathcal S$. For any two stars, each directed disagreement set has at most $M_{k-1}$ vertices. Indeed, all its vertices see the root red under one star and blue under the other, so a monochromatic $(k-1)$-clique of either color would extend in one of the two colorings. Hence $\mathcal S$ has Hamming diameter at most $2M_{k-1}$.

For any finite nonempty cube family of diameter $D$, the mean internal degree is at most $D$. To see this, generate two uniform points $X,Y$ sequentially with opposite uniforms at each coordinate. Given the two histories, let $p_X,p_Y$ be their respective probabilities of a one. Set the bits by $U\le p_X$ and $1-U\le p_Y$ for a fresh uniform $U$. The probability of disagreement is $1-|1-p_X-p_Y|$, at least $\min(p_X,1-p_X)+\min(p_Y,1-p_Y)$. For either marginal, conditioning on all other coordinates gives a bit probability of $0$, $1/2$, or $1$, with $1/2$ exactly when the coordinate flip stays in the family. Concavity of $\min(p,1-p)$ and averaging over the preceding history bound the expected disagreement from below by the probability the flip stays in the family. Summing over coordinates gives the claim, since the coupled distance is at most $D$. Apply this to each star family and then average.

## Opposite-color panels

Using a red clique of size $s$ in one completion and a blue clique of that size in another gives a comparison with $M_{k-s}$. When $R(s,k)=o(n)$ and $2^s\delta_k(n)=o(1)$, the estimate is
$$
                         n\le(1+o(1))2^s M_{k-s}.
$$
The finite bound and its proof use the edge boundary to control the probability of one specified pattern on the $s$ roots. [Finite panel inequality and proof](PANEL_SIGNATURE_BOUND.md)

## Actual orders and records

Taking $n=M_k$ in (1) shows that $\delta_k(M_k)=o(1)$ along all indices implies
$$
\frac{M_k}{M_{k-1}}\le \frac{2}{1-\delta_k(M_k)}+\frac1{M_{k-1}}=2+o(1).
$$
Multiplying the successive ratios and taking $k$th roots gives $\limsup_k R(k,k)^{1/k}\le2$. The same conclusion holds if the boundary tends to zero at orders $n_k=(1-o(1))M_k$.

Conversely, if $\limsup_k k^{-1}\ln M_k>\ln2$, fix any $a$ strictly between them. There are infinitely many strict upper records of $\ln M_k-ak$, since that sequence is unbounded above. At every such record $M_k>e^a M_{k-1}$ and (1) gives
$$
\delta_k(M_k)\ge 1-2e^{-a}-o(1).
$$
This positive lower bound also holds at every sequence of orders $n_k=(1-o(1))M_k$ along those records. More precisely, (1) requires $n-1\le 2M_{k-1}/(1-\zeta)$ whenever $\delta_k(n)\le\zeta<1$. Thus any fixed-factor jump above $2$ imposes a fixed-fraction deletion cost for a vanishing boundary. An order smaller than $M_k$ by that fraction can still be exponentially near the maximum.

These are restrictions on how far the uniform law can be made locally insensitive by vertex deletion. The growing-panel comparison needs the boundary small at the scale of the all-one-color signature. Even the $s$-cube with only its all-red word removed has pivotal probability $1/(2^s-1)$ and assigns zero probability to that signature.
