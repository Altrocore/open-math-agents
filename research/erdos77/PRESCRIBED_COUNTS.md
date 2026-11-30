# Prescribing the number of monochromatic cliques on a common vertex set

Write $R_k=R(k,k)$ and use $R(s,t)$ for the red $s$ versus blue $t$ Ramsey number. Fix integers $q\ge2$ and $k\ge4q+2$. At the single order

$$
 n=R(k,k-4q)-1+q(2k-1),
$$

every integer $0\le h\le q^k$ occurs as the **exact** number of monochromatic $k$-cliques. All such cliques are red, each coloring avoids monochromatic $(k+1)$-cliques, and the colorings agree outside the edges between consecutive layers of a fixed $q(2k-1)$-vertex subset. At most $4q^2(k-1)$ edge colors can vary. The orders satisfy

$$
 \frac{R_k}{\binom{8q}{4q}}\ \le\ n\ \le\ R_k-1.
$$

For example, with $q=2$ this gives every count from zero to $2^k$ on the same set of at least $R_k/12870$ vertices for $k\ge10$. The lower bound is intentionally elementary. It measures how far a statement about all colorings at a given exponential scale can be from a statement about colorings at the exact Ramsey threshold.

## A coloring that counts digit strings

For $h>0$, write $h-1$ in base $q$ in exactly $k$ digits, padding with leading zeros. The first layer has a vertex for each digit and starts in the equal state. Every later layer has $2q$ vertices, one per pair of a state and a digit. The two states say whether the prefix read so far is equal to the target prefix or already smaller. A pair describes the transition on reading its digit. From the smaller state any digit is legal and leaves the state smaller. From the equal state only digits up to the target digit are legal. Only transitions from the equal state may start in the first layer.

Color edges within each layer blue. Between consecutive layers color an edge red precisely when both transitions are legal and the end state of the earlier one equals the start state of the later one. All edges between nonconsecutive layers are red. Illegal transitions stay in the graph with no red edges to adjacent layers. For $h=0$ declare the entire first layer illegal.

A red clique takes at most one vertex from each layer. A red $k$-clique therefore picks one per layer and traces a legal run. The starting state and the digits determine the run uniquely. The accepted digit strings are exactly the integers from $0$ through $h-1$, giving $h$ red $k$-cliques. Every blue clique lies in at most two consecutive layers, so has size at most $4q$.

Take any coloring on $R(k,k-4q)-1$ vertices avoiding red $k$-cliques and blue $(k-4q)$-cliques. Join it to the layers with all cross edges blue. Every red $k$-clique lies in the layers. A blue clique can use at most $k-4q-1$ old vertices and $4q$ vertices from the layers. The same old coloring and the same join work for all $h$, including zero. This last case gives $n\le R_k-1$.

## Comparing with the diagonal threshold

For $1\le b\le k-2$, start with $R(k,k)$ and expand the elementary Pascal inequality $R(s,t)\le R(s-1,t)+R(s,t-1)$ until one parameter first reaches $k-b$. Each term is then at most $R(k,k-b)$. A terminal path with $b$ decrements in one coordinate and $j<b$ in the other must end by decrementing the first coordinate to reach $b$. Counting both possible terminal coordinates gives

$$
 R_k\ \le\ 2\sum_{j=0}^{b-1}\binom{b-1+j}{j} R(k,k-b)
     =\binom{2b}{b}R(k,k-b).
$$

Taking $b=4q$ proves the displayed order estimate. If $q=q_k=o(k)$, it yields

$$
 0\le\frac{\log R_k-\log n}{k}\le\frac{8q\log2}{k}\longrightarrow0 .
$$

Thus both roots have exactly the same subsequential limits, regardless of whether the Ramsey root converges. For instance $q=\lfloor\sqrt k\rfloor$ eventually permits every count up to $\lfloor\sqrt k\rfloor^k$ at one such order.

There is also a conclusion for the largest unrestricted order $U_k(h)$ admitting exactly $h\ge1$ monochromatic $k$-cliques. For any such coloring of order $N\ge R_k$, its expected clique count on a uniform $R_k$-subset is at least one. Thus

$$
 1\le h\,\frac{\binom{R_k}{k}}{\binom Nk}\le h(R_k/N)^k .
$$

The upper bound $N\le h^{1/k}R_k$ also holds for $N<R_k$. Consequently $n\le U_k(h)\le q R_k$ simultaneously for $1\le h\le q^k$. In particular the same exponential rate holds uniformly for the unrestricted maxima if $q=o(k)$.

For exactly one clique there is a closer elementary comparison. Join a red $K_k$ in blue to a coloring on $R(k,k-1)-1$ vertices avoiding red $K_k$ and blue $K_{k-1}$. The planted clique is the unique monochromatic $K_k$. Hence $\lceil R_k/2\rceil+k-1\le U_k(1)\le R_k$. If the minimum at the true threshold is $h_k$, one may retain any one of its cliques and delete one vertex outside it from every other clique. This also gives $R_k-h_k+1\le U_k(1)$. How close these orders come to the threshold in additive terms remains open. [Background on threshold multiplicity](https://doi.org/10.3390/math14193553)

A weighted version realizes every count up to $k^{Dk}$ for any fixed $D>0$, using an off-diagonal Ramsey bound and graphs with a prescribed number of largest cliques. [Proof of the larger range](PRESCRIBED_COUNTS_LARGE.md) · [Finite checks for the digit construction](verify_prescribed_counts.py)
