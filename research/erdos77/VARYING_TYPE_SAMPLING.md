# Clique thresholds with changing type probabilities

Fix a finite symmetric matrix of red edge probabilities. At target order $t$, give each vertex an independent type with probabilities $w_i(t)=\exp(-\alpha_i t+o(t))$, where all $\alpha_i$ are finite. Sample $n=\lfloor e^{at}\rfloor$ vertices with $a>0$. Conditional on types, draw edges independently. For one color, write $p_{ij}$ for its pair probabilities. A probability vector $x$ is feasible if $p_{ij}>0$ for all $i,j$ in its support, including $i=j$. For a subset $S$ of that support, let $x_S$ equal $x$ on $S$ and zero elsewhere, and let $|y|=\sum_i y_i$ for a nonnegative vector. Use $M_{ij}=\log(1/p_{ij})$ on each feasible support.

The critical exponent for this color is
$$
a_* = \inf_{x\ \mathrm{feasible}}
\max_{\varnothing\ne S\subseteq\operatorname{supp}x}
\frac{\alpha\cdot x_S+x_S^{\mathsf T}Mx_S/2}{|x_S|}.
$$
An empty infimum is $+\infty$. If $a>a_*$, the probability of a clique of order $t$ in this color tends to one. If $a<a_*$, it tends to zero. The monochromatic threshold is the smaller of the two color thresholds.

## Proof

For a feasible $x$, put $F(y)=(\alpha-a\mathbf1)\cdot y+y^{\mathsf T}My/2$ on its support. If its maximum ratio in the formula is less than $a-\delta$, then $F(y)\le-\delta|y|$ on $0\le y\le x$. Indeed $F(y)+\delta|y|$ is convex in each coordinate separately since $M_{ii}\ge0$. Successive interpolation between coordinate endpoints bounds its value by a convex combination of its corner values, all nonpositive.

Choose integer quotas $k_i=t x_i+O(1)$ summing to $t$ and supported on $x$. Each used type has $\alpha_i<a$ by its singleton corner inequality. With probability tending to one, simultaneously the type counts $N_i$ on this support satisfy $\log N_i=(a-\alpha_i+o(1))t$, by binomial concentration. Condition on these counts and the type assignments. Among candidate vertex sets with the quotas, all have the same positive probability of being cliques. For two independently uniformly chosen candidates, an overlap profile $d$ has probability at most
$$
\prod_i \binom{k_i}{d_i}(k_i/N_i)^{d_i}.
$$
This follows by fixing the first set and taking a union bound over its possible $d_i$ common vertices of each type. The joint clique probability divided by the product of individual probabilities is $\exp[(d^{\mathsf T}Md-\sum_i M_{ii}d_i)/2]$, since the only repeated edge constraints lie inside the intersection. The product of this ratio and the overlap probability is at most $\exp[t^2F(d/t)+o(t)|d|]$. Clipping $d/t$ down to $x$ changes $F$ and its linear bound by $O(|d|/t^2)$ when no coordinate is clipped, and by $O(1/t)$ otherwise. In the latter case some coordinate of $d$ is linear in $t$, so $O(1/t)=O(|d|/t^2)$. Hence each nonzero profile contributes at most $\exp(-\delta t|d|/2)$ for all sufficiently large $t$. There are at most $(t+1)^m$ profiles for $m$ types. The zero profile contributes at most one, and the second moment proves existence with probability tending to one.

For the other direction, drop the at most $m$ vertices of any candidate clique whose types have $p_{ii}=0$. The remaining profile $z$ after dividing its counts by their sum belongs to the compact union of feasible simplex faces. At each point of this union some $z_S$ has $F(z_S)>0$. There is a finite relative open cover with a positive uniform lower bound on the respective witness values. To see continuity on the union, extend $M$ by assigning zero to its undefined entries, and observe that on each feasible support these entries are unused. The number of retained vertices is $t-O(1)$, so for the original integer subprofile $d$ on the witness $S$ we still have $F(d/t)$ bounded below by a positive constant. The unconditional expected number of cliques of profile $d$ is at most
$$
\prod_i(nw_i(t))^{d_i}\,
\exp\bigl[-(d^{\mathsf T}Md-\textstyle\sum_i M_{ii}d_i)/2\bigr]
=\exp[-t^2 F(d/t)+o(t^2)].
$$
There are polynomially many profiles, and every order-$t$ clique would contain one of these expensive subprofiles. A union bound concludes. If there are no feasible faces, any clique has at most $m$ vertices.

## Varying rates and scope

For two types, take red probabilities $p_{11}=p_{12}=1/2$ and $p_{22}=1$, with $w_2(t)=e^{-\alpha_2t}$ and $w_1(t)=1-w_2(t)$ for $\alpha_2>0$. In either color the type-1-only threshold is $\log 2/2$. Any red candidate with positive type-2 proportion has singleton type-2 cost at least $\alpha_2$ and a pure type-2 red clique attains this threshold. Blue has no feasible support using type 2. Thus the monochromatic exponent is $\min\{\alpha_2,\log 2/2\}$.

If the rate itself varies, let $\alpha_2(t)=A+B\sin(\log\log(t+e))$ with $0<A-B<\log 2/2<A+B$. Taking $a$ strictly between $A-B$ and $\log 2/2$ gives subsequential monochromatic-clique probabilities tending to one and to zero, by applying the theorem along the two subsequences where the rate tends to its extrema. Both subsequences have the same cut limit $W\equiv1/2$ because the second type has vanishing mass. For a fixed finite number of types, there is no escape above $\sqrt2$ even with arbitrary varying weights. At each $t$ a type of probability at least $1/m$ has order proportional to $n$ with high probability, and its denser color stochastically dominates the fair binomial random graph.

For fixed positive block proportions, Doležal, Hladký and Máthé give an exact clique asymptotic in the bounded graphon setting. Isaev and Kang, in their study of chromatic number, give the box-subprofile optimization and its reduction to a corner in the case without exponential scarcity. The argument above adds the linear costs from exponentially changing type probabilities and proves the strict thresholds directly. [Doležal, Hladký and Máthé, Theorem 2.5](https://arxiv.org/pdf/1510.02335) · [Isaev and Kang, Theorem 2.6(b) and Section 4](https://arxiv.org/pdf/2109.00737)
