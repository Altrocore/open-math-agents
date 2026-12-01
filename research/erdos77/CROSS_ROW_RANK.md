# Rank required to join two large Ramsey colorings

Write $M_k=R(k,k)-1$ and use base-two logarithms. At a set of odd indices of positive lower density, a coloring avoiding a monochromatic $K_{k+1}$ can join two prescribed $K_k$-avoiding colorings of sizes above $M_k/2$ by a fixed positive fraction only if its cross-edge matrix has rank linear in $k$. This holds with adversarial errors in every row. The two given colorings may be different, and the cross edges may have arbitrary dependencies.

More precisely, fix $0<\gamma\le1/2$. There is a common set of odd indices, of lower density greater than $1/1000$ among odd integers, for which the following holds for all sufficiently large $k$. Suppose the two colorings each have at least $(1/2+\gamma)M_k$ vertices. In every $K_{k+1}$-avoiding completion, covering the rows of its binary cross-edge matrix by Hamming balls of radius

$$
E=\left\lfloor\frac{\gamma M_k}{10000k}\right\rfloor
$$

requires more than $2^{k/1000}$ balls. Consequently its $\mathbb F_2$-rank exceeds $k/1000$ even after modifying up to $E$ entries in each row. The corresponding statement holds with rows and columns interchanged. In particular the inputs can be true extremizers, prime or otherwise, or prescribed prime seeds satisfying the same size and avoidance hypotheses. This is a necessary condition on a completion when one exists.

## A finite test for a cross-edge matrix

Let the input orders be $n_1,n_2$. Fix a proposed target $t$ and an integer $\ell<t$. Put $b=t-\ell$, $S=R(\ell,\ell)$ and $B=R(b,k)-1$. Choose integers $1\le d\le a<\ell$ and put

$$
D=E+\max\left\{\frac{2\ell E}{d},\
2R(b+a,k)\frac{\binom\ell d}{\binom a d}\right\}.
$$

Assume a row cover by $L$ balls of radius $E$, assigning each row to one covering center. Some of the resulting classes may be empty. If a class has at least $S$ rows, its interior contains a clique $C$ of order $\ell$ in some color $c$. Let $T$ be the columns where the center has color $c$. There are at most $\ell E$ disagreements between $C$ and its center on these columns. If $|T|>2\ell E/d$, at least half of $T$ has at most $d$ disagreements. Remove a uniformly random $a$-subset of $C$. For each of these columns the probability that it now has color $c$ on every remaining row is at least $\binom a d/\binom\ell d$. If $|T|$ also exceeds the second term of the maximum, some choice of removed rows leaves at least $R(b+a,k)$ such columns. They contain a $c$-clique of size $b+a$, since the opposite color avoids $K_k$. Together with the $\ell-a$ retained rows this gives $K_t$. Thus in a $K_t$-avoiding completion every row of this class has at most $D$ entries of color $c$. Label the class with the opposite color.

Discard classes of fewer than $S$ rows, losing at most $L(S-1)$ vertices. Let the remaining red-labeled and blue-labeled groups be $U_R,U_B$. If both groups have more than $B$ vertices, each contains a clique of order $b$ in its label color. Choose one such clique from each group. After dropping at most $2bD$ columns, every remaining column sees each clique entirely in its label color. If $n_2-2bD\ge S$, these columns contain a monochromatic $K_\ell$ which extends one of the two chosen cliques. Consequently one label group has order at most $B$.

For any integer $1\le j<t$, the following three inequalities now exclude a $K_t$-avoiding completion with the proposed row cover:

$$
n_2-2bD\ge S,\qquad
n_1-L(S-1)-B\ge R(j,k),\qquad
n_2-jD\ge R(t-j,k).                                            \tag{1}
$$

Indeed, the larger label group contains a clique of order $j$ in its label color. At most $jD$ columns fail to see all its vertices in that color. The other columns supply the remaining $t-j$ vertices. This finite form also applies at even indices and for unequal input orders, whenever its numerical tests hold.

## Explicit constants for the one-step threshold

For odd $k$, put $j=(k+1)/2$. Every $K_k$-avoiding graph on more than $M_k/2$ vertices contains a clique of order $j$ in **each** color. If it lacked one in color $c$, take two copies and give every cross edge color $c$. A clique of color $c$ then has at most $2(j-1)=k-1$ vertices, and a clique of the other color stays in one copy. This would exceed $M_k$. Equivalently $R(j,k)\le\lfloor M_k/2\rfloor+1$.

Set $t=k+1$, $a=\lceil k/100\rceil$, $\ell=k-a$, $b=a+1$, and $d=\lceil k/1000\rceil$. At any index satisfying

$$
 M_k/M_\ell\ge2^{k/500},                                         \tag{2}
$$

we have $S=M_\ell+1\le1+2^{-k/500}M_k$. Also, for all sufficiently large $k$,

$$
2R(b+a,k)\frac{\binom\ell d}{\binom a d}\le 2^{.16k}.
$$

For details, the binomial Ramsey bound and $\binom uv\le(eu/v)^v$ give
$\limsup k^{-1}\log R(2a+1,k)\le .02\log(51e)$. The ratio of binomials is at most $(\ell/(a-d+1))^d$, with limiting logarithm divided by $k$ at most $.001\log(110)$. Their sum is less than $.150$, leaving room for rounding. The same bound on $R(2a+1,k)$ gives $B\le 2^{.16k}$. The classical random-coloring lower bound yields $\log M_k\ge(1/2-o(1))k$. In particular $2^{.16k}=o(M_k/k)$.

With the radius of the theorem, $D\le 2001E+2^{.16k}$, since $2\ell/d\le2000$. In particular $kD<\gamma M_k/4$ eventually. For $L\le2^{k/1000}$, (2) gives $L(S-1)+B=o(M_k)$. Thus $n_2-2bD\ge S$, and both $n_1-L(S-1)-B$ and $n_2-jD$ exceed $M_k/2$ with slack linear in $M_k$. The integer counts in the last two tests of (1) therefore reach $R(j,k)=R(t-j,k)$. This proves the covering claim. A binary rank-$p$ matrix has at most $2^p$ distinct rows. If changing at most $E$ entries per row produced rank at most $k/1000$, the changed rows would give the forbidden cover.

## Frequency of the indices

Put $g_i=\log M_i-\log M_{i-1}\ge0$ for $i\ge3$ and $A_k=(\log M_k-\log M_{\lfloor .99k\rfloor})/k$ for large $k$. An increment $g_i$ contributes to $A_k$ when $i\le k<i/.99$. For $i\le .99K$ this range lies through $K$. It contains at least $(i/.99-i)/2-O(1)$ odd indices, each with $1/k\ge .99/i$. Hence

$$
\sum_{\substack{k\le K\\k\ \mathrm{odd}}} A_k
\ge .005\log M_{\lfloor .99K\rfloor}-O(\log K)
\ge (.002475-o(1))K ,
$$

where the sum starts at any fixed sufficiently large index. The first error follows from $\sum_{i\le K}g_i/i=O(\log K)$ by summation by parts and the binomial bound $\log M_i\le2i$. Each $A_k\le2$. Odd indices failing (2) contribute less than $(.001+o(1))K$ altogether. The lower density of indices satisfying (2) among the odd integers is therefore at least $.001475$. Only the elementary exponential bounds are used here. [Erdős, *Some remarks on the theory of graphs*](https://users.renyi.hu/~p_erdos/1947-09.pdf)

An earlier rank criterion treats a cut with a specified seed that already forces a monochromatic clique at a smaller threshold. The present constraint uses both prescribed interiors and the half-order test at odd indices. It applies to deterministic completions as well as to joint random choices, for each successful outcome. It supplies no construction of a completion at those indices and does not settle the limit of the diagonal Ramsey roots. [Rank across a seed and its exterior](EXTENSION_GROWTH.md) · [Independent cross-edge completions](RECORD_GLUING_UNEQUAL.md)
