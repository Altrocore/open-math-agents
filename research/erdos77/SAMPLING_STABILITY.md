# Two ways to sample a coloring at the Ramsey threshold

Let $R_k=R(k,k)$, $M_k=R_k-1$, and $h_k$ be the minimum number of monochromatic $k$-cliques in a coloring on $R_k$ vertices. A $k$-extremizer is a coloring on $M_k$ vertices with no monochromatic $k$-clique. Write $T_k$ for the smallest number of monochromatic $(k-1)$-cliques over these extremizers. Count both colors.

Three experiments give expected $k$-clique counts at order $R_k$,

$$
O_k=T_{k+1}\frac{(R_k)_k}{(M_{k+1})_k},\qquad
I_k=2^{1-k}T_k,\qquad J_k=\frac{k-1}{2M_k}T_k .
$$

The first restricts a minimizing $(k+1)$-extremizer to a uniform $R_k$-subset. The second adds a vertex with independent fair incident edges to a minimizing $k$-extremizer. The third clones a uniform vertex of the latter host and gives the twin edge a fair color. Every new clique in the third experiment contains both twins. Each top clique therefore contributes with probability $(k-1)/(2M_k)$. All three means are at least $h_k$.

## A quantitative criterion for the value two

Choose restriction or fair extension by a fair coin. Normalize its mean by the minimum at that order. Put

$$
P_k=\frac{O_k+I_k}{2h_k},\qquad
A_n=\frac1n\sum_{3\le k<n}\frac{\ln P_k}{k}.
$$

There is an absolute $C\ge0$ such that for every $b\ge3$,

$$
\ln2-2A_b-\frac Cb
\ \le\ \frac{\ln M_b}{b}\ \le\
\ln2+\frac{\ln(b-1)}b+\sqrt{8\ln 2\,A_{2b}}. \tag{1}
$$

In particular, **if $A_n\to0$, then $R(n,n)^{1/n}\to2$**. The pointwise bound $\ln P_k=o(k)$ suffices. The averaged hypothesis also permits sparse larger errors. Whether the actual extremizers satisfy this hypothesis remains open.

**Lower bound.** Put $F_k=O_k/h_k$. Since $I_k/h_k\ge1$, we have $F_k\le2P_k-1\le P_k^2$. Fair extension at index $k+1$ gives $T_{k+1}\ge 2^kh_{k+1}$. By the definition of $O_k$,

$$
M_{k+1}\ge2(R_k)_k^{1/k}(h_{k+1}/h_k)^{1/k}F_k^{-1/k}.
$$

Here $(R_k)_k^{1/k}\ge M_k-k+2$. The product of the positive factors $1-(k-2)/M_k$ is bounded away from zero, because $M_k$ grows exponentially. For example, the expected monochromatic clique count in a fair coloring on $\lfloor 2^{(k-1)/2}\rfloor$ vertices is at most $2/k!$. Write $H_k=\ln h_k$. Summation by parts bounds $\sum_{k=3}^{b-1}(H_{k+1}-H_k)/k$ below by $-H_3/3$, since $H_k\ge0$. Taking logs and summing proves the lower bound in (1).

**Upper bound.** The inequality $h_k\le J_k$ gives $P_k\ge I_k/(2J_k)=M_k/((k-1)2^{k-1})$. Set $a=\ln2$ and $L=(\ln M_b-ba-\ln(b-1))_+$. For $0\le j<b$, monotonicity of $M_k$ gives $\ln P_{b+j}\ge (L-ja)_+$, using $b+j-1\le2(b-1)$ and $P_{b+j}\ge1$. The elementary $M_b\le4^{b-1}$ ensures $L\le ba$. Therefore

$$
2b A_{2b}\ge\frac{1}{2b}\sum_{j=0}^{b-1}(L-ja)_+
 \ge\frac{1}{2b}\int_0^b(L-ta)_+dt=\frac{L^2}{4ba}.
$$

This proves the upper bound. Taking $b\to\infty$ and using $R_b=M_b+1$ gives the conditional limit. The Lean module derives the limit from (1) and the average hypothesis. The derivation of (1) from graph counts is a written proof. [Lean statement](ThresholdStability.lean)

## A finite bound on four-cliques

Every red–blue coloring on 42 vertices avoiding a monochromatic $K_5$ has at least **1,736** monochromatic four-cliques. The restriction ratio at index four satisfies

$$
\frac{8432}{1599}\le F_4\le\frac{2414}{287}.
$$

For the lower bound, replace each vertex $v$ by an equal class with independent internal red edges of probability $1/2+u_v$, and keep every between-class color. Write $p_v^\sigma=1/2+\sigma u_v$, with $\sigma=1$ for red and $-1$ for blue. Let $s_i$ count monochromatic $i$-cliques in the original coloring. The limiting monochromatic four-clique probability multiplied by $42^4$ has the following contributions, counted by ordered positions.

* Four distinct classes contribute $24s_4$.
* Three classes contribute $12\sum_\tau\sum_{v\in\tau}p_v^{\sigma(\tau)}$ over monochromatic triangles.
* Each occupied pair $v,w$ contributes $6p_v^\sigma p_w^\sigma+4((p_v^\sigma)^3+(p_w^\sigma)^3)$, for the pair color $\sigma$.
* Each singleton class contributes $(1/2+u_v)^6+(1/2-u_v)^6$.

The published asymptotic four-clique multiplicity bound gives at least $42^4/33.77$ for the total. [Grzesik, Lee, Lidický and Volec](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/on-tripartite-common-graphs/1B3EF2A2954FEAF3EED8F9209D5A6D86)

Write $d_v$ for the red degree and $D_v=\max(d_v,41-d_v)$. Both color degrees are at most 24 by $R(4,5)=25$. Goodman's identity gives $s_3=2912-\tfrac12\sum_v(D_v-17)(24-D_v)$. Each color neighborhood of $v$, viewed in its own color, avoids a four-clique and has independence number at most four. Write $a_v,b_v$ for the numbers of monochromatic triangles through $v$ in its larger- and smaller-degree colors. These are the corresponding neighborhood edge counts. Table 1 of Angeltveit and McKay gives the following sufficient inequalities. [Angeltveit and McKay](https://doi.org/10.1002/jgt.70029)

| $D_v$ | Bounds used | Bias $\delta$ against the larger-degree color |
|---|---|---|
| 24 | $a_v\ge116,\ b_v\le79$ | $1/4$ |
| 23 | $a_v\ge101,\ b_v\le85$ | $1/4$ |
| 22 | $b_v\le92$ | $3/40$ |
| 21 | $b_v\le100$ | $3/40$ |

Let $g=(D-17)(24-D)$. The fair collision ceiling is $B=18(2912)+(5/2)\binom{42}{2}+42/32$. For larger red degree choose $u_v=-\delta$, and otherwise choose $u_v=\delta$. The three-class terms save $12(a_v-b_v)\delta$ per vertex against the fair value, in addition to the Goodman saving $9g$. For two classes the linear and cubic changes sum to $\sum_v(6u_v+4u_v^3)(2d_v-41)$. The quadratic increase is at most $9\sum_{v<w}(u_v^2+u_w^2)=369\sum_v u_v^2$. The one-class penalty is $b(\delta)=(1/2+\delta)^6+(1/2-\delta)^6-1/32$.

The identity $\sum_v(a_v+b_v)=3s_3$ and Goodman's formula give $\sum_v(a_v+b_v-208+3g_v/2)=0$. Thus we may subtract $9/10$ times the latter expression vertex by vertex from the guaranteed saving without changing its sum. The adjusted saving per vertex is at least

$$
9g+12(a_v-b_v)\delta+(2D-41)(6\delta+4\delta^3)-369\delta^2-b(\delta)
-\tfrac9{10}(a_v+b_v-208+3g/2).
$$

For each row of the table this is at least **97**. For $D=21,22$ the coefficient of $a_v$ vanishes. For $D=23,24$ it is positive. The coefficient of $b_v$ is negative in all four rows, so substituting the stated endpoints suffices. The four rational lower bounds, in table order, are $1130783/10240,\ 1006623/10240,\ 199411001271/2048000000,\ 199404089271/2048000000$. Hence

$$
s_4\ge\left\lceil(42^4/33.77-B+42\cdot97)/24\right\rceil=1736 .
$$

The biases in the table give a short certificate after a search over rational biases. A separate grid-based calculation obtains the same integer bound. [Lean arithmetic certificate](FourCliqueSavings.lean) · [Exact Python check](verify_critical_four_cliques.py)

Sampling 42 vertices of any true five-extremizer, then using $R_4=18$ and $h_4=9$, gives the lower bound on $F_4$. [Piwakowski and Radziszowski](https://www.cs.rit.edu/~spr/PUBL/paper40.pdf)

For the upper bound, $M_5$ lies between 42 and 45. At order 42, an explicit coloring in McKay's catalogue has 2,297 monochromatic four-cliques. The verifier checks all its four- and five-subsets. At order $n=43,44,45$, every same-color common neighborhood of a monochromatic triangle has size at most four, giving $s_4\le s_3$. Both color degrees are at most 24, so Goodman's identity gives $s_3\le\binom n3-12n(n-25)$. Multiply each count by $\binom{18}{4}/(9\binom n4)$. The largest upper bound is $2414/287$ at $n=43$. [McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Exact arithmetic and embedded witness](verify_critical_four_cliques.py) · [Independent small checks](verify_sampling_experiments.py)

## A counterexample to using saturation alone

Color a five-cycle red and its complement blue. Iterate lexicographic substitution $q$ times from a single vertex. The largest monochromatic clique has $r=2^q$ vertices. For $q\ge1$ there are $5^{r-1}$ such cliques in each color, by choosing an outer edge of that color and a top clique in both parts.

The minimum number of top cliques completed by any one-vertex extension is $b_q=2^{r-1}$. Given an extension, let $a_i,c_i$ count the red and blue completions in part $i$, with $s_i=a_i+c_i\ge b_{q-1}$. Label the five parts independently red with probabilities $a_i/s_i$. In every labeling at least two edges have the same color as both ends. If one label occurs at least four times, it supplies at least three matches. In a three-to-two split the triple has either two matching edges or one matching edge and a matching complementary pair. Weight each matching probability by $s_i s_j$. Their sum is the actual completion count, hence at least $2b_{q-1}^2$. Equality with both outer matches in a prescribed color follows by choosing three consecutive parts in that color's cycle and using pure minimizing extensions in each part. The singleton base has $b_0=1$.

The fair extension thus exceeds the optimum by a factor exactly $(4/5)(5/4)^r$. These colorings are vertex-saturated and have polynomial order $5^q$ in the clique size $r$. Their separation rules out deriving a subexponential estimate from vertex saturation alone. [Finite recurrence check](verify_sampling_experiments.py) · [Five-cycle Lean statements](CycleStar.lean)
