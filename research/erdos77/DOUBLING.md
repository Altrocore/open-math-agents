# A uniform bound after a low diagonal Ramsey number

Write $r_k=R(k,k)^{1/k}$. If $m$ tends to infinity along any sequence on which $r_m\to\sqrt 2$, the following bounds hold on that sequence.

| Range of $k$ | Strict upper bound on the limsup of the largest $r_k$ in the range |
|---|---:|
| $m\le k\le 5m/4$ | 2.090 |
| $m\le k\le 3m/2$ | 2.406 |
| $m\le k\le 7m/4$ | 2.619 |
| $m\le k\le 2m$ | 2.780 |
| $k=2m$ | 2.765 |

For instance, if such a sequence has successive indices at most twice the previous index, then $\limsup_k r_k<2.780$. The existence of the low sequence and the frequency of its indices are open. The estimates here use elementary Ramsey inequalities and finite arithmetic. They apply to the actual Ramsey numbers. The argument selects largest avoiding colorings, whose vertex-extension property enters in the first step.

There is also a numerical converse at the endpoint. If $\liminf_m r_{2m}\ge3.3$, then $\liminf_m r_m>2.11$ along the same sequence. Otherwise one could pass to a subsequence with $\limsup_m r_m\le2.11$. The same calculation initialized at $c=\ln(2.11)$ gives $\limsup_m \ln r_{2m}\le1.19266592<\ln(3.3)$, a contradiction.

## Removing a red clique and a blue clique simultaneously

Put $D=P=96$, $u=\lceil m/D\rceil$. For positive grid indices $i,j\le 2D$, let $F_{ij}$ denote a certified upper bound on
$$
 \limsup_m m^{-1}\ln R(iu,ju).
$$
An initial bound is $H(i,j)/D$, where $H(v,w)=(v+w)\ln(v+w)-v\ln v-w\ln w$, by the binomial Ramsey bound. The convention is $0\ln0=0$. For $i,j\le D$ we may also use $c=\ln(2)/2$. In fact $0\le Du-m<D$. On $n=R(a+1,b)-1$ vertices, Turán's theorem in the blue graph gives a red vertex degree at least $n/(b-1)-1$. Its red neighborhood has fewer than $R(a,b)$ vertices, so $n\le(b-1)R(a,b)$. Changing either threshold by $O(D)$ near $m$ therefore costs $O_D(\ln m)$ in the logarithm. The same initialization works with any $c$ for which $\limsup_m\ln r_m\le c$.

Consider a largest coloring with no red $K_{iu}$ and no blue $K_{ju}$. Write $L_R=iu-1$ and $L_B=ju-1$. There are distributions on red $L_R$-cliques and blue $L_B$-cliques that induce the same vertex distribution $\mu$ when a uniform clique vertex is chosen. Indeed, every partition has either such a red clique in its first class or such a blue clique in its second class, since one could otherwise add a vertex with that partition of incident colors. If the convex hulls of the normalized clique indicators were disjoint, a separating linear functional would give a partition contradicting this property. Constant partitions also show that both families are nonempty. [Finite proof for unequal clique sizes](CommonCliqueMarginals.lean)

For some $b\in\{0,\ldots,P-1\}$ at least a $1/P$ fraction of all vertices have red neighborhood mass in $[b/P,(b+1)/P]$. Put $p=b/P$ and $q=1-(b+1)/P$. Their blue neighborhood mass is at least $q-1/L_R$, since $\mu(v)\le1/L_R$. Choose the two cliques independently and take independent uniform subsets of $hu$ red roots and $tu$ blue roots. A positive red decrement must satisfy $h<ip$, and a positive blue decrement must satisfy $t<jq$. A zero decrement always has survival probability one.

For each vertex in the selected bin the red survival probability is at least
$$
 \binom{\lfloor p L_R\rfloor}{hu}\big/\binom{L_R}{hu}.
$$
Indeed, conditional on the red clique the numerator counts its subsets in the red neighborhood, and the piecewise linear interpolation of the binomial coefficient in its top argument is convex. The blue estimate uses $q-1/L_R$. For each fixed vertex the two survival events are independent. Stirling's formula, the strict eligibility conditions and $u/m\to 1/D$ give a cost in log order divided by $m$ of at most
$$
 C(i,h,p)+C(j,t,q),\qquad C(i,h,p)=\frac{H(h,i-h)-H(h,ip-h)}D,\qquad C(i,0,p)=0.
$$
Some choice leaves that many common neighbors on the exponential scale. Each surviving clique in either color extends by the roots of that color. Thus, for the chosen bin, every eligible pair with $h+t>0$ gives the upper bound $F_{i-h,j-t}+C(i,h,p)+C(j,t,q)$ on the host rate. Minimize over these pairs and maximize over bins. An empty minimum leaves the initial upper bound available. The code computes the two minima successively, allowing a one-color decrement. All grid cells used on the right have strictly smaller index sum.

## Controlling the remaining cells by a density argument

Fix red threshold $a=xu$ and sweep the blue threshold $v$ from $(y-1)u$ to $yu$. The blue threshold varies during this argument. Upper bounds used at blue coordinate $y$ hold throughout by monotonicity. A previously established cap $U$ for the current endpoint also holds throughout. Fix $p=b/P$ with $0<b<P$. In a critical coloring on $n=R(a,v)-1$ vertices, if some vertex has at least $(1-p)n-1$ blue neighbors, then $n\le R(a,v-1)/(1-p)$. Otherwise all red degrees are at least $pn-O(1)$. There are two bounds in this latter case.

* **Largest red clique.** For $1\le h<xp$ put $d=(x-h)u$. If a largest red clique has size $L<d$, the current host is already bounded by $R(d,v)$. Otherwise choose $s=L+1-d$ of its vertices. Each clique vertex has red degree at least $pn-O(1)$, so the average number of red neighbors in the clique, taken over host vertices, is at least $(p-o(1))L$ on any positive-rate sequence. Convexity gives a choice of $s$ roots with at least $n\binom{\lfloor(p-o(1))L\rfloor}{s}/\binom{L}{s}$ common red neighbors. They avoid a red $K_d$ by maximality of $L$. The cost is bounded by $C(x,h,p)$ uniformly over $L<a$. To see this, for $L/u\to z\in[x-h,x]$ the limiting cost times $D$ equals $z\int_0^{1-(x-h)/z}\ln((1-w)/(p-w))\,dw$. Both the prefactor and the upper integration limit increase with $z$. The resulting host rate is at most $F_{x-h,y}+C(x,h,p)$.
* **Dependent random choice.** Take $s=hu$ for any $1\le h<x$. Set $A=F_{h,y}$, $B=F_{x-h,y}$, and $I=(U+\sum_{l=x-h+1}^{x-1}F_{l,y})/D$. The number of red $s$-cliques is at most $\prod_{w=0}^{s-1}R(a-w,v)$ by exposing their vertices in order. Its logarithm is at most $(I+o(1))m^2$ by grouping the $s$ factors in intervals of length $u$ and using their upper endpoints. Choose $d'=\lfloor zm\rfloor$ uniform vertices independently with replacement. Their common red neighborhood has expected order at least $n(p-O(1/n))^{d'}$. Delete one vertex from each surviving red $s$-clique. The remainder has order less than $R(s,v)$. Each such clique in the host has fewer than $R(a-s,v)$ common red neighbors and survives with probability at most $(R(a-s,v)/n)^{d'}$. If the host rate were $E>\max(A,B)$ and $(E-A)(E-B)>I\ln(1/p)$, choosing $I/(E-B)<z<(E-A)/\ln(1/p)$ would make the expected neighborhood grow faster than $R(s,v)$, while the expected number of surviving cliques tends to zero. This proves the terminal upper bound $(A+B+\sqrt{(A-B)^2+4I\ln(1/p)})/2$. [Dependent random choice, Fox and Sudakov](https://arxiv.org/abs/0909.3271)

Let $T$ be the minimum of all eligible terminal bounds. At most $u$ blue descents occur before hitting the previous grid endpoint or a terminal case. All terminal bounds are uniform in the intervening integer threshold, as one can take any maximizing subsequence of those thresholds. The cell therefore has upper bound
$$
 \max\{F_{x,y-1},T\}+D^{-1}\ln(1/(1-p)).
$$
The additive one between the critical order and its Ramsey number contributes at most a polynomial factor after iteration. The checker minimizes over $p$, then repeats in the transposed orientation with the new cap. It skips a sweep at the axis. Each use of $U$ refers to the bound established *before* that sweep.

## From grid rates to every index

Indices $m\le k\le Du$ are covered by the seed. If $(i-1)u<k\le iu$, the logarithm of the root has upper limit at most $D F_{ii}/(i-1)$, uniformly within that cell. At the specific index $k=2m$ the denominator is $2m$, so $F_{2D,2D}/2$ suffices. There are finitely many cells, and each inequality in the table is strict in the replay.

The checker bounds logarithms by range reduction and the positive series for $2\operatorname{atanh}(z)$ on $0\le z\le1/3$, with a geometric tail. It rounds upper bounds outward after each operation. Square roots use an initial floating-point guess and verify the enclosing integer squares. The proof of the recurrence is given above. The finite arithmetic can be replayed from this directory with a C++17 compiler.

~~~sh
c++ -std=c++17 -O2 verify_doubling.cpp -o /tmp/check-erdos77-doubling
/tmp/check-erdos77-doubling
~~~

[Integer replay](verify_doubling.cpp)
