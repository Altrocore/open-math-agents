# Prescribing monochromatic clique counts within a polynomial factor of the Ramsey threshold

Write $R(s,t)$ for the least order forcing a red $K_s$ or a blue $K_t$. For every fixed $D>0$, there is a constant $C_D$ such that, for every sufficiently large integer $k$, a single integer $n_k$ satisfies
$$
             k^{-C_D}R(k,k)\le n_k<R(k,k).
$$
For every integer $0\le h\le\lfloor k^{Dk}\rfloor$ there is a coloring on those same $n_k$ vertices with exactly $h$ monochromatic $K_k$'s. All of them are red, and every red clique has order at most $k$. The proof constructs a graph with this count and with blue clique number $O_D(\log k)$, then joins it in blue to an off-diagonal Ramsey coloring. The resulting bound improves the order estimate in the [earlier prescribed-count construction](PRESCRIBED_COUNTS_LARGE.md).

## A coloring with many maximum red cliques

For every sufficiently large integer $r$, there is a coloring $F$ on at most $2^{3r/4}$ vertices, with red clique number $r$, blue clique number less than $128r$, and at least $2^{r^2/5}$ red $K_r$'s. We use the ordered vector-pair construction and triangular rank argument from Bradač's work. The counting estimates below establish the additional condition on maximum red cliques. [Bradač, *Off-diagonal Ramsey numbers*, §§2–3](https://arxiv.org/abs/2605.28793v3)

Let $B=\mathbb F_2^r\setminus\{0\}$, $P=2^r-1$ and $m=\lfloor P^{3/4}\rfloor$. Independently for each position $i\in[m]$, draw $b_i$ uniformly from $B$ and $a_i$ uniformly from the affine hyperplane $a_i\cdot b_i=1$. For $i<j$, color $ij$ red when $a_i\cdot b_j=0$ and blue otherwise. On a red clique the matrix $(a_i\cdot b_j)$, with both indices in vertex order, is lower triangular with unit diagonal. Its rank is the clique's order, and its factorization through $\mathbb F_2^r$ bounds that rank by $r$.

On any fixed $r$ positions, the probability that their ordered columns form a basis is
$$
  \prod_{j=0}^{r-1}\frac{2^r-2^j}{2^r-1}
    \ \ge\ \prod_{j=1}^r(1-2^{-j})\ \ge\ \frac14 .
$$
The last bound follows by separating the factor $1/2$ and using $\prod_{j=2}^r(1-2^{-j})\ge1-\sum_{j=2}^r2^{-j}$. Conditional on any such basis, row $i$ in its induced order pairs to zero with all $r-i$ later columns with probability $2^{-(r-i)}$, since independent columns impose independent linear conditions, including its unit diagonal. The rows are conditionally independent. Thus the probability these positions are red is at least $2^{-\binom r2}/4$.

Set $s=128r$ and let $\mathcal B$ be the event that a blue $K_s$ exists anywhere. On a specified $s$-set first draw its rows independently and uniformly from all of $\mathbb F_2^r$, independently of its columns. All diagonal conditions then hold with probability $2^{-s}$, so conditioning on them multiplies an event probability by at most $2^s$.

In this unconditioned experiment, process the $s$ positions in order. Before a step let $D'\subseteq B$ consist of the columns pairing to one with every previous row. For the blue clique to survive, its next column must belong to $D'$, with probability $|D'|/P$. An empty $D'$ precludes survival. For a uniform next row $a$, the number of columns $b\in D'$ satisfying $a\cdot b=0$ has mean $|D'|/2$ and variance $|D'|/4$. Indeed distinct nonzero binary columns are linearly independent and give pairwise independent indicators. Call a row bad if this number is less than $|D'|/4$. By Chebyshev and the independence of the next row and column, the conditional probability of a surviving bad step is at most $4/P$. Each good row reduces the eligible set by a factor at most $3/4\le e^{-1/4}$. At the $(j+1)$st good step the probability the column qualifies is at most $e^{-j/4}$, regardless of the intervening bad steps. Summing all patterns, applying the diagonal conditioning and taking a union bound gives
$$
 \Pr(\mathcal B)\le m^s2^s\sum_{g=0}^s\binom sg(4/P)^{s-g}
                       \exp[-g(g-1)/8].
$$
Writing $L=\ln P$, using $\sum_g\binom sg=2^s$, $4^{s-g}\le4^s$ and maximizing $g(L+1/8)-g^2/8$ over real $g$ yields
$$
 \ln\Pr(\mathcal B)\le -sL/4+s\ln16+2(L+1/8)^2\le-10r^2
$$
for all sufficiently large $r$. Indeed $L/r\to\ln2$ and the coefficient of $r^2$ tends to $-32\ln2+2(\ln2)^2<-10$.

Let $X$ count red $r$-cliques. Subtracting the bound on $\mathcal B$ for each prescribed $r$-set gives
$$
 \mathbb E[X\,\mathbf 1_{\mathcal B^c}]
 \ \ge\ \binom mr\left(2^{-\binom r2}/4-e^{-10r^2}\right)
 \ \ge\ 2^{r^2/5}
$$
eventually. For the last inequality use $\binom mr\ge(m/r)^r$ and $\log_2 m=(3/4+o(1))r$. Some realization $F$ has the stated properties. Let $Q$ be its actual number of red $K_r$'s and $T=\lceil\log_2 Q\rceil$. We have
$$
        r^2/5\le\log_2 Q\le r\log_2 m\le3r^2/4,
$$
so in particular $T>r$ for large $r$.

## Encoding a digit with a bounded blue clique number

For $0\le d<Q$ we use a coloring $X(d)$ on $4T$ vertices with red clique number at most $T$, exactly $d$ red $T$-cliques, and blue clique number at most eight. Give it $T$ layers. Each contains the four pairs (state, bit), with states *equal* and *less*. For $d>0$ compare an input to the $T$-bit representation of $d-1$, most significant bit first. The first layer must start equal. From equal, a lower bit goes to less, the matching bit stays equal, and a higher bit is illegal. From less, both bits are legal and stay less. Both final states are accepted. For $d=0$ mark every first-layer transition illegal and use the all-zero comparison word in the other layers.

Within a layer make all edges blue. Between consecutive layers make an edge red exactly when both transitions are legal and the earlier one's end state matches the later one's start state. All more distant edges are red. Since $T\ge2$, a red $T$-clique takes one legal vertex per layer. The path is determined by the input bits, giving precisely the $d$ inputs from $0$ through $d-1$, with none when $d=0$. Every blue clique lies in at most two consecutive layers. The vertices, including the illegal transitions, are present for every digit. [Elementary digit construction](PRESCRIBED_COUNTS.md)

## Encoding the full count

Set $r=\lceil (10D+10)\log_2 k\rceil$ and use the preceding $F,Q,T$. Put
$$
     \ell=1+\left\lfloor\frac{k-T}{r}\right\rfloor,\qquad
     J=\lceil T/r\rceil,\qquad K=(\ell-1)r+T .
$$
For large $k$, $0\le k-K<r$ and $\ell\log_2 Q\ge(k-T)r/5>Dk\log_2 k$. Hence even the largest requested count fits in $\ell$ base-$Q$ digits. Write $h=\sum_{i=1}^{\ell}d_iQ^{\ell-i}$ with leading zeros allowed.

In each outer layer $i$ put three disjoint blocks and make all edges between them blue. Label the blocks by their start and end states, ordered $0<1$.

| Block | Transition | Internal coloring | Red clique cap | Number at the cap |
|---|---|---|---:|---:|
| $E$ | $0\to0$ | red $K_r$ | $r$ | $1$ |
| $L$ | $1\to1$ | a copy of $F$ | $r$ | $Q$ |
| $X_i$ | $0\to1$ | $X(d_i)$ | $T$ | $d_i$ |

For distinct outer layers $i<j$, color every edge between two blocks by this rule.

- If $j-i=1$, use red exactly when the earlier end equals the later start.
- If $2\le j-i\le J$, use red exactly when the earlier end is at most the later start.
- If $j-i>J$, use red.

A red clique uses at most one block per occupied layer. Write $v$ for the number of occupied switch blocks $X_i$ and $a$ for the number of occupied layers. Its size is at most $ra+(T-r)v$. Suppose it uses two consecutive switches in the list of occupied switches. After the first switch the state is $1$ and before the second it is $0$. All occupied layers strictly between them use constant-state blocks. Consequently some consecutive pair of occupied layers in this interval has earlier end $1$ and later start $0$. The red-edge rule requires that pair's distance to exceed $J$, leaving at least $J$ empty layers strictly between them. The intervals between successive switches have disjoint interiors. For $v\ge2$ this gives $a\le\ell-J(v-1)$ and clique size at most
$$
       K-(rJ-(T-r))(v-1)<K.
$$
For $v=0$ its size is at most $\ell r<K$. For $v=1$ equality at $K$ requires every layer to be occupied and each chosen block to contribute its full cap. Adjacent-layer compatibility then requires $E$ before the unique switch and $L$ after it. Every such sequence is red-compatible even at distances $2$ through $J$. A switch in layer $i$ contributes exactly $d_iQ^{\ell-i}$ maximum-size choices. Thus the red clique number is at most $K$ and the number of red $K$-cliques is exactly $h$, including when $h=0$.

A blue clique uses $E$ blocks from at most one layer and $L$ blocks from at most one layer, since like constant-state blocks are red to each other. Its occupied switch layers have diameter at most $J$, giving at most $J+1$ such layers. Its size is therefore at most
$$
                    b=1+128r+8(J+1)=O_D(\log k).
$$
Add $k-K$ mutually red vertices, red to every vertex already present. Every red $k$-clique uses all added vertices and a red $K$-clique from the layers. These added vertices do not increase the stated blue cap. The resulting core has a common order $u=\ell(r+m+4T)+k-K$ for every $h$.

## The common Ramsey order

Take a coloring on $R(k,k-b)-1$ vertices avoiding red $K_k$ and blue $K_{k-b}$, which is defined for sufficiently large $k$. Join it to the core with blue edges throughout. Every red $K_k$ lies in the core. A blue clique contains at most $(k-b-1)+b=k-1$ vertices. The order
$$
                   n_k=R(k,k-b)-1+u
$$
is the same for all $h$, and $h=0$ gives $n_k<R(k,k)$.

Expand $R(s,t)\le R(s-1,t)+R(s,t-1)$ from $(k,k)$ until one coordinate first reaches $k-b$. Each terminal Ramsey number is at most $R(k,k-b)$ by symmetry and monotonicity. If the other coordinate has decreased $j<b$ times, the last step in the terminal direction was forced. The number of terminal paths is therefore
$$
       2\sum_{j=0}^{b-1}\binom{b-1+j}{j}
        =\binom{2b}{b}\le4^b .
$$
Thus $n_k\ge R(k,k-b)\ge4^{-b}R(k,k)$, proving the polynomial bound. Whether one can attain a fixed positive fraction of $R(k,k)$ for this entire range of counts remains open here. A related question for a blue triangle-free core asks whether a triangle-free graph with independence number $k$ can have more than $2^{O(k)}$ maximum independent sets. [Bucić, Chudnovsky and Codsi, Question 9](https://arxiv.org/html/2406.07799v1)
