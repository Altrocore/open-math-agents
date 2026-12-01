# Free edges throughout one infinite Ramsey coloring

There is a partial coloring of the pairs of positive integers in which each pair is fixed red, fixed blue, or free. Write $S_k=(\sqrt2/e)k2^{k/2}$. There are increasing integer orders $N_k=(1-o(1))S_k$ with the following simultaneous properties for every sufficiently large $k$.

* Every assignment of red or blue to the free edges avoids monochromatic $K_k$ on the first $N_k$ vertices.
* For any two disjoint sets $A,B$ among those vertices, each of size at least $C k^2\ln\ln k$, at least $|A||B|/(2k\ln\ln k)$ of their joining edges are free, for an absolute constant $C$.

In particular a single choice of the fixed edges leaves at least a constant times $N_k^2/(k\ln\ln k)$ coordinates independently assignable at that prefix. These are witnesses at the leading constant of Spencer's lower bound. The relation between the constructed orders and the maximum $R(k,k)-1$ on an exponential scale is open. [Spencer](https://doi.org/10.1016/0097-3165(75)90071-0) · [Nested two-color construction](NESTED_RAMSEY_WITNESSES.md)

## Compatible cliques

Set $f(h)=\max(1,\ln\ln(\max(h,3)))$, $\theta_h=1/(h f(h))$, $H_k=\sum_{h=2}^k 1/f(h)$, and
$$
 N_k=\left\lfloor S_k\exp\!\left(-\frac{H_k+5\ln k}{k-2}\right)\right\rfloor.
$$
Since $H_k=o(k)$, the claimed asymptotic and eventual strict increase follow. Fix a large starting index $k_0$ and a finite final index $K$. Independently for each edge among the first $N_K$ vertices, let $j$ be its first prefix index in $[k_0,K]$. Make it free with probability $\theta_j$, and otherwise give it a fair fixed color.

At level $i$ forbid each $i$-set $Q\subseteq[N_i]$ compatible with a monochromatic clique, meaning that it misses at least one of the two fixed colors. Retain the constraint only when $|Q\cap[N_j]|<j$ at every $k_0\le j<i$. A violation at the first violated level survives this pruning. Order the vertices of a retained set by nondecreasing first prefix index. Its $h$th vertex enters no earlier than level $\max(h,k_0)$, since otherwise it would violate the retention rule at level $h-1$ when $h>k_0$. Its $h-1$ pairs with earlier vertices therefore have free probabilities at most $\theta_{\max(h,k_0)}$. The chance that no fixed edge has a specified color is the product of $(1+\theta_j)/2$ over its edges. A union bound over the two colors and $1+x\le e^x$ bound the probability of a retained bad event by
$$
        p_i=2^{1-\binom i2}e^{H_i}.
$$

Use weights $x_i=2p_i$ and join constraints sharing an edge. The sum of weights at level $i$ through any one edge is at most
$$
 2p_i\binom{N_i-2}{i-2}\le
 4\,2^{-\binom i2}\frac{S_i^{i-2}}{(i-2)!}i^{-5}=O(i^{-11/2}).
$$
For the last estimate substitute $S_i$ and apply Stirling's bound. A retained event at level $h$ uses at most $\binom{\min(i,h)}2$ edges in prefix $i$. Its total neighboring weight is consequently $O(\sum_{i\ge k_0}i^{-7/2})<1/2$. The asymmetric local lemma applies because the product of the neighboring $1-x_i$ is at least one minus their sum. Write $\mathcal C$ for joint avoidance.

## Counting free edges in every large cut

An edge $e$ first seen at $j_e$ meets constraints of total weight $O(j_e^{-9/2})$. For an event on a specified edge set $T$, conditioning on $\mathcal C$ costs a factor at most $\exp(O(\sum_{e\in T}j_e^{-9/2}))$. Indeed, constraints avoiding $T$ are jointly independent of the event, and the local-lemma induction bounds the successive remaining conditional avoidance probabilities below by $1-x_i$. All constants are independent of the finite final index. [Conditional local lemma](https://arxiv.org/abs/1001.1231)

For disjoint $A,B$ in prefix $k$ let $T=A\times B$ and $\mu=\sum_{e\in T}\theta_{j_e}$. Before conditioning, the independent free-edge indicators have lower-tail probability at most $e^{-\mu/8}$ for a count below $\mu/2$. Choose $k_0$ so large that the preceding conditioning cost is at most $e^{\mu/16}$, using $j^{-9/2}/\theta_j\to0$. For $a=|A|$ and $b=|B|$ we have $\mu\ge ab/(k f(k))$ and at most $N_k^{a+b}$ choices at fixed sizes. Since $ab/(a+b)\ge\min(a,b)/2$ and $\ln N_k=O(k)$, choosing $C$ large leaves a summable bound $\sum_{k\ge k_0}\sum_{a,b\ge Ck^2 f(k)}e^{-k(a+b)}<1$. There is a suitable template through every finite $K$. Restriction preserves all earlier requirements, so an infinite branch of the finitely branching tree of suitable prefixes gives the result.

The proof works with any nondecreasing $f(k)\to\infty$ such that $f(k)=o(k^{7/2})$, with the cut size and density changed to $Ck^2 f(k)$ and $1/(2k f(k))$.

## Random flips in a uniformly chosen valid coloring

A separate fixed-order consequence concerns the distribution in the [one-edge test](EDGE_NOISE.md). At $n=\lfloor S_k\exp(-5\ln(k)/k)\rfloor$, a uniformly chosen labeled avoider has probability $O(k^{-11/2})$ of being invalidated by a single specified edge flip. To see this, start with independent fair edges and forbid monochromatic $k$-sets. With weights twice their probabilities, the summed weight through any one edge is $O(k^{-11/2})$ by the same rooted bound, taking $H_k=0$ and using $e^{-5(k-2)\ln(k)/k}=O(k^{-5})$. Conditioning on avoidance produces the uniform law. Each $k$-set containing the specified edge is a witness only if all its other edges have the same color. This has unconditioned probability $2^{2-\binom k2}$. Conditioning increases it by at most $\exp(O(k^2 k^{-11/2}))$. Summing over the $\binom{n-2}{k-2}$ possible sets proves the estimate. Along a prescribed sequence of $r$ edge flips independent of the starting coloring, the probability of ever exiting is at most $O(r k^{-11/2})$, by the first-exit count on the fair cube. Thus every $r=o(k^{11/2})$ gives survival with probability tending to one at these constructed orders.
