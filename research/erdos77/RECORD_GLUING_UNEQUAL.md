# Random gluing of two different Ramsey colorings

Let $M_k=R(k,k)-1$ and $a=\limsup_k(\ln M_k)/k$. If $a>\ln\sqrt2$, there are a fixed $\theta>0$ and infinitely many $k$ with the following property. Choose **any two** $k$-avoiding colorings of order $M_k$, possibly a coloring and its color reversal. Keep their internal edges and color the cross edges independently and fairly. With probability tending to one the result contains exponentially many vertex-disjoint monochromatic cliques of size at least $(1+\theta)k$, up to integer rounding. This is a restriction on a proposed way of propagating a high exponential growth rate. It leaves open whether exceptional choices of the cross edges can propagate that rate.

The same result applies to arbitrarily different independent cross-edge probabilities in $[w,1-w]$ whenever $a>\tfrac12\ln(1/w)$, for fixed $0<w\le1/2$. For a **common** cross-edge probability $p$, one can allow every $0\le p\le1$, even chosen from the two fixed input colorings, if $a>\ln((1+\sqrt5)/2)$. The thresholds here are sufficient conditions.

## A short clique in a specified color

Fix $0<\alpha<a$ and take successive records of $\ln M_k-\alpha k$. There are infinitely many since that sequence is unbounded above. On those records $M_k\ge c e^{\alpha k}$ and $M_j\le M_k e^{-\alpha(k-j)}$ for $2\le j\le k$. Use natural logarithms and write $H(x,1)=(1+x)\ln(1+x)-x\ln x$.

Let $0<\gamma,\lambda<1$ with $\tau=\gamma+\lambda>1$. Put $r=\lfloor\gamma k\rfloor$, $h=\lfloor\lambda k\rfloor$ and
$$
 b_1=\alpha-H(\gamma,1),\qquad b_2=\alpha(1-\lambda).
$$
Suppose both are positive and
$$
                 b_1\gamma+b_2\lambda>\gamma\lambda\ln(1/w).                 \tag{1}
$$
Fix any nonnegative deficit sequence $d_k=o(k)$. The bounds are uniform over pairs in which both blocks have at least $M_k e^{-d_k}$ vertices. In the second block choose a uniform $R(h,h)$-subset, then one of its monochromatic $h$-cliques by a fixed rule. Some color $c$ has selection probability at least one half. Condition on it to obtain a law on $h$-cliques of color $c$. For any fixed set of $j$ vertices, its inclusion probability is at most $2\exp[-(b_2-o(1))kj]$, since all its vertices had to be in the random subset. The record estimate supplies the ratio of subset size to block size.

In the first block choose a uniform $R(r,k)$-subset. It must contain a $c$-clique of order $r$ because a clique of the opposite color of order $k$ is forbidden. Select one to obtain a law with $i$-point inclusion probabilities bounded by $\exp[-(b_1-o(1))ki]$. Here the classical binomial upper bound gives $\ln R(r,k)\le (H(\gamma,1)+o(1))k$. Thus the two laws always have the **same** color, even for opposite input colorings. [Erdős and Szekeres](https://www.numdam.org/item/CM_1935__2__463_0/)

## Probability and disjoint packing

Independently draw one clique from each law. They specify a rectangle of $rh$ cross edges. A rectangle is successful when all its edges have color $c$. By monotone coupling it suffices to work with independent probability $w$ of color $c$ on each edge. For two independent rectangles, write $i,j$ for the sizes of the intersections on the two sides. The normalized sum of joint success probabilities over pairs sharing a cross edge, **weighted by both rectangle laws and including the diagonal**, is bounded by
$$
 S_k=\sum_{i=1}^{r}\sum_{j=1}^{h}
   2\binom ri\binom hj
   e^{-(b_1-o(1))ki-(b_2-o(1))kj}w^{-ij}
 \le \exp[-(b_1+b_2-o(1))k].
$$
The overlap probabilities follow by conditioning on the first rectangle and taking a union bound over its subsets. For bounded $i+j$ the least linear saving occurs at $i=j=1$. For larger overlaps put $u=i/k$, $v=j/k$. The expression $b_1u+b_2v-uv\ln(1/w)$ is bilinear on $[0,\gamma]\times[0,\lambda]$. By (1) and positivity of the two rates it stays nonnegative at all four corners even after decreasing both rates by a sufficiently small fixed constant. Interpolation then gives a saving of at least $c_0 k(i+j)$, absorbing the binomial factors and rounding. Splitting at a sufficiently large fixed $i+j$ proves the displayed estimate.

For any $\epsilon>0$ choose $z=\exp[(b_1+b_2-\epsilon)k]$ and attach a private independent activation coin to each rectangle of weight $v$, with activation probability $zv/w^{rh}$. This is at most one for large $k$ because the maximum weight is at most $2\exp[-(b_1\gamma+b_2\lambda-o(1))k^2]$ and (1) is strict. The expected number of activated successes is $z$ and the sum of dependent distinct ordered pair probabilities is at most $z^2 S_k=o(z)$. Janson's inequality makes the probability of no success at most $\exp(-z/2)$ eventually. [Janson and Warnke](https://arxiv.org/abs/1406.1248)

These bounds hold uniformly after deleting any fixed $m=\lfloor\exp(ck)\rfloor$ vertices from the two blocks together, for any $0<c<\min(\alpha,b_1+b_2)$. The surviving blocks still have order at least $M_k e^{-o(k)}$. Their color and clique laws may be chosen again. There are at most $(2M_k+1)^{m+1}$ deletion choices, with logarithm $O(km)$ since $M_k<4^k$. Taking $\epsilon$ sufficiently small gives a union bound. Thus with high probability every such deletion leaves a monochromatic $(r+h)$-clique. A smaller deletion set can be padded to size $m$, so greedily removing cliques gives at least $\lfloor m/(r+h)\rfloor$ disjoint ones; at least half have the same color.

## Thresholds and the scope of the conclusion

First take $\lambda=1-\gamma$. After division by $\gamma$, (1) becomes
$$
   \alpha(2-\gamma)>H(\gamma,1)+(1-\gamma)\ln(1/w).
$$
For $2\alpha>\ln(1/w)$ this holds for sufficiently small fixed $\gamma>0$, and $b_1>0$ as well. Now increase $\lambda$ by a sufficiently small fixed amount. All inequalities remain strict and $\tau>1$. This proves the first conclusions by choosing $\alpha<a$. As an explicit example at $\tau=1.1$ and $w=1/2$, take $\gamma=0.22$, $\lambda=0.88$. A record slope $\alpha=0.802$ suffices for arbitrary pairs of inputs. Identically colored copies admit a stronger threshold by taking equal clique sizes. [Exact numerical checks](verify_record_gluing.py) · [Balanced case](RECORD_GLUE.md)

For the claim uniform in a common bias, choose $\ln((1+\sqrt5)/2)<\alpha<a$. There is a fixed $w$ with $e^{-2\alpha}<w<1-e^{-\alpha}$ and $w\le1/2$, since $e^{-2\alpha}+e^{-\alpha}<1$. If both colors have probability at least $w$, the preceding argument applies. Otherwise the more likely color has probability greater than $1-w$. For the fixed common bias result take true extremizers as inputs. Put $u=\lfloor\delta k\rfloor$ for a small constant $\delta>0$. After deleting fewer than $M_{u+1}$ vertices from the source, its remainder still has a clique of the more probable color of order $k-u$. Otherwise, insert a disjoint $(u+1)$-avoider of size $M_{u+1}$, joining all its vertices to the remainder in that color. A mixed clique has at most $(k-u-1)+u=k-1$ vertices and the construction would beat $M_k$.

Let $v=\alpha+(1-\delta)\ln(1-w)$. For sufficiently small positive $\delta$ and $\theta$, $v>H(\theta+\delta,1)$, since $\alpha+\ln(1-w)>0$. Even after any fixed deletion of $m=\lfloor e^{ck}\rfloor$ vertices with $0<c<\min(\delta\ln\sqrt2,v,\alpha)$, the classical lower bound gives $m<M_{u+1}$ eventually. Choose the surviving source clique just established. Its common neighborhood in the surviving target has binomial mean at least $\exp[(v-o(1))k]$. The probability of falling below $R(\lceil(1+\theta)k\rceil-k+u,k)$ is at most $\exp[-\exp((v-o(1))k)]$ by a binomial lower-tail bound. Above that threshold a clique of the required color gives a monochromatic clique of size $\lceil(1+\theta)k\rceil$. Union over all deletion sets and greedy removal give the exponential packing also in this case. Decrease $\theta,c$ if needed to work in both bias regimes.

## An equivalent test for the candidate answer

The following three statements are equivalent.

1. $R(k,k)^{1/k}\to\sqrt2$.
2. For every sufficiently large $k$ there are two $k$-avoiding colorings, each of order at least $M_k e^{-o(k)}$, whose independent fair cross edges give a $k$-avoiding union with probability $1-o(1)$.
3. At those same near-extremal orders there is a pair at each sufficiently large index for which the fair gluing avoids a monochromatic $K_{k+s_k}$ with probability at least $e^{-k^2}$, for some nonnegative $s_k=o(k)$.

If the first statement holds, take two blocks of $n=\lfloor2^{k/2}\rfloor$ vertices and color everything independently and fairly. The expected number of monochromatic $k$-cliques on $2n$ vertices is bounded by $2^{1+3k/2}/k!$, which tends to zero. Averaging over the internal edges gives a fixed pair with the claimed conditional success probability; positive success implies both inputs avoid $K_k$. Here $\ln(M_k/n)=o(k)$ by the first statement. The second statement implies the third. If the first fails, the classical lower bound implies $a>\ln\sqrt2$. Choose a record slope strictly between the two and use (1) at $w=1/2$ with $\tau>1$. The no-success probability for **every pair** on those records is at most $\exp[-\exp(ck)]$ for some $c>0$. Since $r+h>k+s_k$ eventually, this contradicts the third statement. The same proof permits a probability lower bound $\exp[-\exp(o(k))]$ in that statement.

This reduces the candidate answer to a two-block probability at near-maximum orders. A single deterministic successful completion has probability at least $2^{-n_1n_2}$ under fair gluing of blocks of orders $n_1,n_2$. That lower bound alone is too small for the criterion. Proving the required supply of completions for the actual Ramsey orders remains open.

In statement 3 it even suffices to use indices $j_i$ with $j_{i+1}/j_i\to1$. Given a high record $k$, take the first such $j_i\ge k$, so $j_i=k+o(k)$. Its two inputs still have order at least $M_k e^{-o(k)}$ by monotonicity. In the short-clique argument replace $R(r,k)$ by $R(r,j_i)$, whose same binomial exponent is $H(\gamma,1)+o(1)$ per $k$. If an input is much larger than $M_k$, restrict it first to $M_k$ vertices. The long-clique distribution still uses the record bound on $R(h,h)$. The forced size $r+h$ exceeds $j_i+s_{j_i}$ eventually, giving the same contradiction. The positive formulation permits multiplicatively dense test indices.

There is also a way the test could distinguish nonconvergence from a limit larger than $\sqrt2$. If a limit larger than $\sqrt2$ exists, then for any $\alpha$ below its logarithm and any fixed $0<\lambda<1$, the inequality $\ln(M_k/M_{\lfloor\lambda k\rfloor})\ge \alpha(1-\lambda)k$ holds at every sufficiently large index. Thus the obstruction holds at every such index, without selecting records. An exponential improvement over the classical lower root along one sequence, together with successful fair gluing as in statement 3 along any infinite sequence, would therefore disprove existence of the limit. Neither ingredient has been obtained here.
