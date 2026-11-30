# How many twins can a random Ramsey coloring accept?

Fix $1<\tau<2$, put $n=\lfloor2^{k/2}\rfloor$, $t=\lfloor\tau k\rfloor$, and color the edges of $K_n$ independently and fairly. Keep every original vertex. Each marked vertex receives **one twin**. Between distinct fibers copy the original edge color, and choose the color within each doubled fiber freely. Let $Z_k$ be the greatest number of marked vertices for which the resulting coloring avoids monochromatic $K_t$’s. Both the marks and their colors may depend on the entire original coloring. Set $Z_k=0$ if the original coloring already contains such a clique.

Then $\log_2\max(1,Z_k)/k$ converges in probability to
$$
x_\tau=
\begin{cases}
\sqrt{\tau(\tau-1)}-(\tau-1),&1<\tau<4/3,\\
\tau/4,&4/3\le\tau<2.
\end{cases}
$$
For $\tau=1.1$ this is $\sqrt{0.11}-0.1=0.231662\ldots$. With probability tending to one the same original coloring avoids monochromatic $K_k$’s and admits an unrestricted extension on $\lfloor2^{t/2}\rfloor$ vertices avoiding monochromatic $K_t$’s. Thus even the best choice of twins adds $o(n)$ vertices while an unrestricted extension can increase this seed's order by an exponential factor. The seed is sampled at the classical lower-bound scale. The theorem makes no assumption about the structure of colorings on $R(k,k)-1$ vertices.

## A prescribed set of marks

A fair coloring on $\lfloor2^{a/2}\rfloor$ vertices has an expected number of monochromatic $K_a$’s at most $2^{1+a/2}/a!$. In particular, the original coloring avoids monochromatic $K_k$’s with probability tending to one. Fix $0<x<x_\tau$ and double an arbitrary prescribed set of $m=\lfloor2^{xk}\rfloor$ vertices using red twin edges. Every blue clique projects injectively. On a $k$-avoiding seed, a red $K_t$ must project to a red $q$-clique with $\lceil t/2\rceil\le q<k$, of whose vertices at least $i=t-q$ are marked. The expected number of choices of such a clique with $i$ designated marks is at most $m^i n^{q-i}2^{-\binom q2}$. Writing $y=q/k$, the base-two logarithm is at most $k^2F_x(y)+O(k)$ uniformly, where
$$
F_x(y)=x(\tau-y)+(2y-\tau)/2-y^2/2 .
$$
On $[\tau/2,1]$ this strictly concave quadratic is maximized at $y=\max(\tau/2,1-x)$. In the interior its maximum is $[x^2+2(\tau-1)x-(\tau-1)]/2$. At the left endpoint it equals $x\tau/2-\tau^2/8$. The maximum increases strictly with $x$, and its zero is the displayed $x_\tau$, with the change of formula at $\tau=4/3$. For $x<x_\tau$ the maximum is strictly negative. Floors shift the endpoints by $O(1/k)$, so summing over $q$ shows the marks work with probability tending to one.

## Ruling out every larger set of marks

Fix $x_\tau<x<1/2$ and again let $m=\lfloor2^{xk}\rfloor$. We show that, simultaneously for every $m$-set $W$ and either color $c$, doubling all of $W$ in color $c$ creates a $K_t$ of that color. This bounds $Z_k$ by $2m$ since any larger marking contains at least $m$ marks of the same color.

First take $\tau<4/3$ and put $y=1-x_\tau$. Choose $q=\lfloor yk\rfloor$, $i=t-q$ and $b=2q-t$. Consider $q$-sets comprising exactly $i$ vertices from $W$ and $b$ from its complement. A monochromatic $q$-set of color $c$ gives the required $K_t$, using both copies at its $i$ marked vertices. Write $a=\tau-y$ and $d=2y-\tau$, so $i=ak+O(1)$ and $b=dk+O(1)$. Here $a,d>0$, $d<1$, $a<2x$, and $F_x(y)>0$. Indeed $x_\tau>\tau-1$ when $\tau<4/3$, giving $a=\tau-1+x_\tau<2x$. Also $F_{x_\tau}(y)=0$ and its coefficient of $x$ is positive.

For $4/3\le\tau<2$, instead take $q=i=\lceil t/2\rceil$, $b=0$, and look entirely inside $W$. Doubling a monochromatic $q$-clique gives at least $t$ vertices. In this case $a=\tau/2<2x$ and $d=0$. This choice includes the boundary and odd $t$.

For fixed $W,c$, let $\mu$ be the expected number of the chosen $q$-cliques of color $c$. Use the Janson bound $\Pr(\text{none})\le\exp(-\mu^2/(2\bar\Delta))$, where $\bar\Delta$ sums joint probabilities over ordered candidate pairs sharing an edge, including identical pairs. The underlying independent bits indicate edges of color $c$. [Janson and Warnke, *The lower tail: Poisson approximation revisited*](https://arxiv.org/abs/1406.1248)

Two independent uniformly chosen candidates that overlap in $l$ vertices of $W$ and $j$ outside it share $\binom{l+j}{2}$ edges. Their overlap probability is at most $(i^2/m)^l(b^2/(n-m))^j$, by a union bound over the overlapping positions of the first candidate. Omit the outside factor when $b=0$. Thus $\bar\Delta/\mu^2$ is bounded by the sum over $l+j\ge2$ of
$$
2^{-xkl-kj/2+\binom{l+j}{2}+O((l+j)\log k)}.
$$
For $l+j=2$ each term is at most $2^{-2xk+O(\log k)}$. For $3\le l+j\le xk/4$, the quadratic term is at most $(xk/8)(l+j)$ and the exponent is at most $-(2x+\Omega_x(1))k$ for large $k$.

For the remaining overlaps put $u=l/k$, $v=j/k$. The saving divided by $k^2$, up to $o(1)$, is
$$
P(u,v)=xu+v/2-(u+v)^2/2 .
$$
This is concave on $[0,a]\times[0,d]$. When $d>0$, its three nonzero corner values are $a(x-a/2)>0$, $d(1-d)/2>0$, and $F_x(y)>0$. When $d=0$ the nonzero endpoint has value $a(x-a/2)>0$. Expressing a point as a convex combination of corners shows $P$ is positive away from the origin and bounded below by a positive constant when $u+v\ge x/4$. The $O(1/k)$ rounding of the rectangle preserves this last bound for large $k$. There are only $O(k^2)$ overlap pairs. Altogether,
$$
\bar\Delta/\mu^2\le 2^{-(2x-o(1))k}.
$$
The failure probability for fixed $W,c$ is consequently at most $\exp(-2^{(2x-o(1))k})$. There are at most $2\binom nm\le 2n^m$ choices of $W,c$, whose logarithm is $O(k2^{xk})$. The union bound proves the claimed simultaneous exclusion and hence the upper bound on the limiting exponent.

## Unrestricted extension of the same seed

Sample a fair coloring on $\lfloor2^{t/2}\rfloor$ vertices, designating the first $n$ as the seed. The first-moment estimate above at $a=t$ shows that the full coloring avoids monochromatic $K_t$’s with probability tending to one. Its seed has exactly the distribution used in both twin estimates. Thus, jointly with the avoidance and twin conclusions, this coupling gives an unrestricted extension of the same seed. Conditioning the seed on its $K_k$ avoidance preserves every probability-tending-to-one statement, since the conditioning event itself has probability tending to one.
