# Ramsey colorings close to templates with sublinear type count

For every fixed $C>2$, there are arbitrarily large red-blue colorings on $n$ vertices whose largest monochromatic clique has size at most $C\log_2 n$ and that are within $O_C(n^2/\log n)$ edge changes of a template with $\Theta_C(n/\log n)$ types. A template here is a coloring whose edge color depends only on the types of its endpoints.

There are also colorings avoiding monochromatic $K_t$ on $n=2^{t/2}t^{1-o(1)}$ vertices within $o(n^2)$ changes of a template with $o(n)$ types.

## The construction and finite bound

Start with a fair independent red-blue seed on $N$ vertices. Replace each seed vertex $i$ by a fiber with vertices $(i,j)$ for $j\in[f]$. Within each fiber color all edges red. Across distinct fibers use the seed color, flipping it exactly when the two indices $j$ coincide.

The unmodified seed blow-up with the same internal colors is an $N$-type template. The number of changed edges is exactly $f\binom N2$, a fraction $(N-1)/(Nf-1)$ of all pairs on $n=Nf$ vertices.

Let $t>f$ and $q=t-f$. In a monochromatic clique, if one occupied fiber contributes at least two vertices, its chosen indices must be disjoint from those of every other occupied fiber. Indeed, an index in common would give one cross pair of equal indices and one of unequal indices, and their colors would differ. In particular the fibers contributing at least two vertices contribute at most $f$ vertices altogether. Thus a monochromatic $K_t$ contains a monochromatic $q$-set using distinct fibers.

For a fixed set of $q$ distinct fibers, one index in each, and a desired color, the $\binom q2$ seed edges each have one prescribed color. These independent requirements hold with probability $2^{-\binom q2}$. The union bound gives
$$
\Pr(\text{monochromatic }K_t)
\le 2\binom Nq f^q 2^{-\binom q2}
\le 2\left(\frac{en}{q}2^{-(q-1)/2}\right)^q.
$$
If $q>N$, no $q$-set of distinct fibers exists and the first bound is zero. Whenever the bound is less than one, some seed gives the desired avoider.

## Parameter choices

Fix $0<c<1/(e\sqrt2)$. For each sufficiently large $t$, choose an integer $f\to\infty$ with $f=o(\log t)$, put $q=t-f$, and take $N=\lfloor c q2^{q/2}/f\rfloor$. The probability bound is at most $2(ec\sqrt2)^q$, tending to zero. The resulting order is
$$
n=(c+o(1))q2^{q/2}
  =2^{t/2}t^{1-o(1)},
$$
since $2^{-f/2}=t^{-o(1)}$. The type count is $n/f$ and the edited fraction is at most $1/f$.

For fixed $C>2$, take $N\to\infty$ and $f=\lfloor(C-2)\log_2 N/2\rfloor$. At $q=\lceil 2\log_2 n\rceil$ the factor inside the finite bound is at most $e\sqrt2/q$, which tends to zero. Thus the largest monochromatic clique has order less than $q+f$, which is below $C\log_2 n$ for large $N$. This gives the claimed logarithmic compression factor and edit bound. Taking instead $1\ll f\ll\log N$ gives a monochromatic clique bound of $(2+o(1))\log_2 n$ with sublinear type count and vanishing edit fraction.

The seed proof uses independent fair colors. The examples achieve the classical lower-bound exponential rate and make no claim about approximation complexity at the true maximum order $R(t,t)-1$. They preclude a linear type lower bound for the entire class of $C$-Ramsey colorings when the allowed edit distance is $o(n^2)$.
