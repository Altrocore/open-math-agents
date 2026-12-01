# A sharp example for the clique bound under local edge dependence

Fix $0<w\le 1/2$. Let $n=gb$, with $g$ classes of size $b$, and let $g\to\infty$. There is a random red–blue coloring with homogeneous red marginal $w$ and blue marginal $1-w$ whose red clique number satisfies, with probability tending to one,
$$
 \omega_{\rm red}
 =2\log_{1/w}g-2\log_{1/w}\log_{1/w}g+O_w(1).
 \tag{1}
$$
The edge indicators have a dependency graph of mean closed degree $B=\Theta(b^2)$ in the singleton-versus-joint-vector sense. Thus the effective order in (1) is $n/\sqrt{B}$ up to absolute constant factors. In particular, when $b^2\le n$ the term subtracted from $2\log_{1/w}n-2\log_{1/w}\log_{1/w}n$ is $\log_{1/w}B+O_w(1)$. This establishes the sharp dependence loss for guarantees about a specified color. [Local dependence convention of Brody and Sanchez](https://arxiv.org/abs/1506.01083)

## The coloring

Independently assign each vertex $u$ a fair bit $s_u$, each pair of distinct classes $A,B$ a fair bit $t_{AB}$ and a Bernoulli-$(2w)$ bit $a_{AB}$, and each within-class vertex pair $u,v$ a Bernoulli-$(2w)$ bit $a_{uv}$. Addition of fair bits is modulo two. Color edges by these rules.

- Within a class, $uv$ is red if $a_{uv}=1$ and $s_u\ne s_v$.
- Between $A$ and $B$, $uv$ is red if $a_{AB}=1$ and $s_u+s_v=t_{AB}$.

Each fair-bit test passes with probability $1/2$, independently of its activation bit. Thus each edge is red with probability $w$. At $w=1/2$ one can omit all activation bits.

## The dependency graph

Join two distinct cross edges when they belong to the same unordered pair of classes. Join each internal edge to every other edge incident with either of its endpoints. These undirected adjacencies define $\Gamma$ on all $\binom n2$ edge indicators.

For a cross edge in $A,B$, the whole vector of nonneighbors is determined by the vertex bits and random choices outside the pair $(a_{AB},t_{AB})$. Conditional on all these other variables, the cross edge is still red with probability exactly $w$. An internal edge $uv$ depends only on $s_u,s_v,a_{uv}$, and its nonneighbors use none of these variables. This proves the required independence from the joint vector. A cross edge has closed degree $b^2+2(b-1)$, and an internal edge has closed degree $2n-3$. The fraction of internal edges is $(b-1)/(n-1)$, so
$$
 B=\frac{n-b}{n-1}\bigl(b^2+2(b-1)\bigr)
      +\frac{b-1}{n-1}(2n-3)=\Theta(b^2)\qquad(g\ge2).
$$

The order $b^2$ can also be necessary for **every** valid dependency graph of this law. For $w<1/2$, two distinct cross edges in the same class pair pass independent fair-bit tests before applying their shared activation. Their joint red probability is $w/2>w^2$, so every such pair must be adjacent. For $w=1/2$, assume $n-2b\ge b^2-1$. Fix $u\in A,v\in B$. For each $(u',v')\in A\times B$ other than $(u,v)$, choose a different $z\notin A\cup B$. The four observations $uz,u'z,vz,v'z$ recover $s_u+s_{u'}$ and $s_v+s_{v'}$ by comparing colors. When the two endpoints in a comparison coincide, its value is zero and both observations are omitted. Together with the color of $u'v'$, these comparisons determine the color of $uv$. The $b^2-1$ resulting sets of observed edges are pairwise disjoint. Each must contain a neighbor of $uv$, since the fair color of $uv$ is a function of its observations. The cross edges make up at least half of all edges for $g\ge2$, giving the same order of mean closed degree as above.

## Counting red cliques

Within one class the red graph is bipartite. A red clique meeting two classes contains at most one vertex in each. Indeed, two red-adjacent vertices in one class have opposite bits, so no external vertex can be red-adjacent to both. Consequently every red clique of order $r\ge3$ gives $r$ distinct classes and a bit $s_A$ for each, such that
$$
 a_{AB}=1,\qquad t_{AB}=s_A+s_B
$$
on all pairs of those classes. A sign assignment and its simultaneous complement impose identical constraints. For fixed classes and an assignment modulo complementation, the probability of all constraints is $w^{\binom r2}$ by independence over class pairs. Therefore
$$
 \Pr(\omega_{\rm red}\ge r)\le {g\choose r}2^{r-1}w^{\binom r2}
    \le \tfrac12\left(\frac{2eg\,w^{(r-1)/2}}r\right)^r.
$$
Write $q=1/w$ and $L=\log_q g$. For $r=\lceil 2L-2\log_q L+1+2\log_q(4e)\rceil$, we have $g\,w^{(r-1)/2}\le L/(4e)$ and $r\ge L$ eventually. The probability above tends to zero. Conversely, fixing one representative per class gives exactly $G(g,w)$ on those representatives. Conditional on the vertex bits, its edges are independent Bernoulli-$w$ variables with the same product distribution for every assignment. The classical clique-number lower bound for $G(g,w)$ gives the other side of (1). [Bollobás and Erdős, *Cliques in random graphs*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/cliques-in-random-graphs/27321102B82EDEEF362556BE714FACD9)

The opposite color has a clique of size at least $\lceil b/2\rceil$ within every class, by taking the more frequent vertex bit. Thus (1) gives a sharp test for the universal lower bound on the smaller color clique number, while this construction can have blue cliques much larger than (1).
