# One-step growth by duplicating vertices of a random Ramsey coloring

Fix $0<c\le 1/(e\sqrt2)$ and let $n=\lfloor c k2^{k/2}\rfloor$. Color the edges of $K_n$ independently and fairly. With probability tending to one the coloring avoids monochromatic $K_k$’s. If each vertex may receive one twin and the goal is to avoid $K_{k+1}$, the largest possible number of added twins is

$$
2^{(x_c+o(1))\sqrt{k}},\qquad x_c=\sqrt{-2\log_2(ec)}.
$$

The same exponent holds with adaptive deletion and more copies. Let $2\le Q=Q_k$ be integers with $\log_2 Q=o(\sqrt k)$. Replace each vertex by an arbitrarily colored set of between zero and $Q$ vertices, copying the old colors between different nonempty sets. Let $Z_k$ be the maximum resulting order minus $n$, over outputs avoiding monochromatic $K_{k+1}$’s. Then

$$
\frac{\log_2\max(1,Z_k)}{\sqrt{k}}\ \longrightarrow\ x_c
\quad\text{in probability}.                                      \tag{1}
$$

All choices may depend on the entire original coloring. The lower bound uses a prescribed set of red twins with every original retained. Thus (1) also gives the asserted answer for ordinary twins. The same result permits replacement sets of unrestricted size when at least $n/k^A$ original vertices have nonempty replacements, for any fixed $A>0$. All logarithms in the proof are base two.

## Lower bound using prescribed twins

The expected number of original monochromatic $K_k$’s is at most $2(c e\sqrt2)^k/\sqrt{2\pi k}$ by Stirling’s inequality. Fix $0<x<x_c$ and give each of $m=\lfloor 2^{x\sqrt k}\rfloor$ prescribed vertices one red twin. On an originally $K_k$-avoiding graph, any new monochromatic $K_{k+1}$ is red. If it uses both copies at $i$ roots, its projection uses $q=k+1-i$ distinct vertices, of which $b=k+1-2i$ are used once. For $2\le i\le\lfloor(k+1)/2\rfloor$ the expected number of candidate projections with specified doubled roots is at most

$$
\frac{m^i n^b}{i!b!}\,2^{-\binom q2}.
$$

Here $bk/2-\binom q2=(i-i^2)/2$. Use $b!\ge(b/e)^b$ and the tangent line at $b=k$ to the concave function $b\log(e c k/b)$, with its continuous value at zero. Its upper bound is $k\log(ec)+(b-k)\log c$. The logarithm of the displayed expectation is consequently at most

$$
k\log(ec)+xi\sqrt k-i^2/2+O_c(i+1)
\ \le\ k\bigl(\log(ec)+x^2/2\bigr)+O_{c,x}(\sqrt k).
$$

The coefficient of $k$ is negative. Summing over $i$ proves the lower bound with probability tending to one.

## A clique after any profitable selection

Fix $x_c<y<x$. Suppose an output has net gain greater than $2^{x\sqrt k}$ and deletes a set $D$ of $d$ original vertices. There are at least $(d+2^{x\sqrt k})/(Q-1)$ enlarged sets. In each choose a monochromatic pair. One color occurs in at least half the sets. Among these retain a set $W$ of $u$ roots, taking all of them or truncating at $\lfloor n/(2Q)\rfloor$, whichever is smaller. Write $N=n-u-d$ for the available vertices outside $W$. For all large $k$,

$$
u\ge u_0=\lceil2^{y\sqrt k}\rceil,\qquad d\le 3Qu,\qquad N\ge n/(2Q)\ge u.       \tag{2}
$$

Indeed a positive gain requires more than $n/Q$ nonempty sets. Without truncation the lower bound on the number of enlarged sets gives the first two inequalities. With truncation the first holds because $\log Q=o(\sqrt k)$, and $3Qu\ge n$ for large $k$.

Set $i=\lfloor y\sqrt k\rfloor$, $b=k+1-2i$, and $q=i+b$. For fixed disjoint $W,D$ satisfying (2), count cliques of the chosen color using $i$ vertices in $W$ and $b$ among the $N$ available outside. Each such clique gives $2i+b=k+1$ vertices of its color in the output. The mean count is

$$
\mu=\binom ui\binom Nb2^{-\binom q2}.
$$

At the reference values $u=u_0$, $N=n$, Stirling’s formula and the identity above give

$$
\log\mu_0=k\bigl(\log(ec)+y^2/2\bigr)+O_{c,y}(\sqrt k\log k).
$$

In particular $\mu_0/u_0^2$ grows exponentially in $k$. Uniformly in (2), $\mu/u^2$ grows faster than every polynomial in $k$. To see this, increasing $u_0$ to $u$ increases the first binomial factor by at least $(u/u_0)^i$. For $u\le n/(10Qk)$ we have $N\ge n-(3Q+1)u\ge n(1-O(1/k))$, so decreasing $n$ to $N$ costs at most a constant factor in the second binomial. For larger $u$ we have $\log(u/u_0)\ge k/2-O_y(\sqrt k+\log Q+\log k)$. The gain in the first binomial then has logarithm $\Omega_y(k^{3/2})$, whereas $N\ge n/(2Q)$ limits the loss in the second to $O(k\log(2Q))=o(k^{3/2})$. This also absorbs $2\log u=O(k)$.

## Overlaps and the simultaneous bound

For two independent uniform candidates let $l$ count their common vertices in $W$ and $j$ their common outside vertices. Their normalized joint occurrence contribution is

$$
T(l,j)=
\frac{\binom il\binom{u-i}{i-l}}{\binom ui}
\frac{\binom bj\binom{N-b}{b-j}}{\binom Nb}
 2^{\binom{l+j}{2}} .
$$

Janson’s inequality bounds the probability of no candidate clique by $\exp[-1/(2\sum_{l+j\ge2}T(l,j))]$. The sum includes identical candidates. We show uniformly that it is at most $k^{O(1)}/u^2$. [Janson and Warnke, *The lower tail: Poisson approximation revisited*](https://arxiv.org/abs/1406.1248)

* For fixed $l$ the ratio $T(l,j+1)/T(l,j)$ is
  $2^{l+j}(b-j)^2/[(j+1)(N-2b+j+1)]$. It is less than one for $j\le k/3$ and greater than one for $2k/3\le j<b$ at all large $k$, using (2) and $l=O(\sqrt k)$. In the middle, the chance of at least $j$ common outside vertices is at most $(b^2/N)^j$. Consequently $\log T(l,j)\le-jk/2+j^2/2+o(k^2)=-\Omega(k^2)$ uniformly for $k/3-O(1)\le j\le2k/3+O(1)$.
* At the low endpoint $j=0$, $l\ge2$, the bound $(i^2/u)^l2^{\binom l2}$ is log-convex in $l$. At $l=2$ it is $2i^4/u^2$. At $l=i$ it is at most $u^{-2}$ for large $k$, since $\log u\ge y\sqrt k$ and $i=y\sqrt k+O(1)$. For $l=0,1$ the first allowed $j$ is $2-l$. These two terms are at most $2b^4/N^2$ and $2i^2b^2/(uN)$, respectively.
* At the high endpoint $j=b$ the ratio $T(l+1,b)/T(l,b)$ equals $2^{b+l}(i-l)^2/[(l+1)(u-2i+l+1)]$ for $l<i$. It exceeds one since $u\le n$ and $b=k-O(\sqrt k)$. The largest term is $T(i,b)=1/\mu$.

The bounds cover all $O(k^2)$ terms, giving the claimed sum estimate. For fixed $u$ there are at most $\exp[O(kQu)]$ choices of $W,D$ and the color, since $d\le3Qu$ and $\log n=O(k)$. Janson gives failure probability $\exp[-u^2/k^{O(1)}]$ per choice. By (2), $u/(Qk^A)\to\infty$ for every fixed $A$. Summing the failure probabilities over the at most $n$ possible values of $u$ gives $o(1)$. This proves the upper bound in (1).

## Arbitrary internal colors and the uniform clique factors

Fix any nonnegative $g=g(k)=o(\sqrt k/\log k)$. With probability tending to one, every output with at least $n2^{-g}$ nonempty replacement sets satisfies a deterministic size bound $Q=2^{o(\sqrt k)}$ on each set, even when no such bound was imposed. This includes $g=A\log k$ for any fixed $A$.

Put $s=\lfloor n2^{-g}/3\rfloor$, $L=\lceil 2g+6\log k\rceil$ and $a=k-L$. With high probability **every** $s$-subset contains a red $K_a$ and a blue $K_a$. Indeed for a fixed subset and a fixed color the mean is $\nu=\binom sa2^{-\binom a2}$, with

$$
\log\nu=a\left[(L+1)/2-g+\log(e c k/(3a))\right]+O(\log k)
          =\Omega(k\log k).
$$

The normalized Janson overlap for $j$ shared vertices is $\binom aj\binom{s-a}{a-j}2^{\binom j2}/\binom sa$. The same consecutive-ratio calculation as above, with no vertices in $W$, makes these terms decreasing up to $k/3$, exponentially small in $k^2$ on the middle interval, and increasing from $2k/3$ to $a$. Here $\log s=k/2+o(k)$ and $a=k-o(k)$. The endpoints at $j=2,a$ are at most $2a^4/s^2$ and $1/\nu$, respectively. Thus the failure probability is at most $\exp[-s^2/k^{O(1)}]$, which beats the $2\binom ns\le2^{n+1}$ choices since $s=n2^{-o(\sqrt k)}/3+O(1)$.

Among the occupied roots, each one sees at least $s$ others in some color. Take a clique of order $a$ in that color there. Using one representative at each of its roots shows that the corresponding internal color has cap at most $L$, while the other has cap at most $k$. The binomial Ramsey bound limits every replacement set to at most $\binom{k+L}{L}$ vertices. Its logarithm is $O((g+\log k)\log k)=o(\sqrt k)$, so (1) applies.

The same random coloring typically has strong fractional clique factors. Both minimum color degrees are $(1/2+o(1))n$. The degree criterion for $t=\lfloor .12k\rfloor$ has threshold at most $\exp[(.344+o(1))k]=o(n)$ in natural logarithms. Hence for every fixed $\delta>0$, both colors have a fractional perfect $K_t$-factor after **every** deletion of at most $(1/2-\delta)n$ vertices. Nevertheless (1) bounds the attainable one-step growth under duplication. This concerns random seeds at the classical lower-bound scale. The growth of optimum seed orders $R(k,k)-1$ and the existence of their root limit remain open. [Uniform clique factors](UNIFORM_CLIQUE_FACTORS.md) · [Twins for a fixed proportional threshold increase](RANDOM_TWIN_GAIN.md)
