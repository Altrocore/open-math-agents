# The square-root power in the noisy-star estimate

Let $G$ be a red–blue coloring on $m$ vertices with no monochromatic $K_{r+1}$, where $r\ge3$. A fair star attaches a new vertex by independent fair edges. A noisy star first chooses a uniform old vertex $v$, copies its incident colors to the new star, and flips each copied color independently with probability $p$. The edge from the new vertex to $v$ is an independent fair bit. Write $I(G)$ and $E_p(G)$ for the respective expected numbers of new monochromatic $K_{r+1}$'s. If $G$ has $T>0$ monochromatic $r$-cliques, then $I(G)=2^{-r}T$. Use natural logarithms and put

$$
  D_r(G,p)=\frac1r\ln\!\left(\frac{m E_p(G)}{2^r I(G)}\right).
$$

For every fixed $\beta>1/2$, choose any $\alpha$ with $1/2<\alpha<\min(\beta,1)$. For every sufficiently small fixed $p>0$, and then every sufficiently large $r$ depending on $p$, there is such a coloring $G$ with exactly one monochromatic $K_r$ and

$$
                       D_r(G,p)\ge p^\alpha .
$$

In particular, no constant $C$ gives a uniform upper error $C p^\beta+o_{r\to\infty}(1)$ for all these hosts, even if the last error is allowed to depend on fixed $p$. Indeed $p^\alpha/p^\beta\to\infty$. With $k=r+1$, the difference between $k^{-1}\ln(I/E_p)$ and $k^{-1}\ln m-\ln 2$ is exactly $(\ln 2-rD_r)/k$. The construction gives general avoiding hosts. Its implications for hosts of the exact extremal order $R(k,k)-1$ remain open.

## The coloring and its red cliques

Fix $1/\alpha<\kappa<2$ and $0<\eta<1$ with $2(1-\eta)>\kappa$. Put $x=p^\alpha$, $u=\ln(1/x)$, and $j=\lfloor xr\rfloor$. Take $q$ to be the largest power of two at most $\eta/(16xu)$. For all sufficiently small $p$, $q\ge4$ and $q>\eta/(32xu)$. The field size stays fixed as $r$ grows.

In $\mathbb F_q^r$, take one representative per nonzero scalar class of vectors having exactly $j$ nonzero coordinates and coordinate sum zero. Call this set $B$, of size $Q$. To count zero-sum strings of $j$ nonzero entries, choose the first $j-1$ entries with nonzero sum. The last entry is then determined. Their counts satisfy $A_1=0$ and $A_j=(q-1)^{j-1}-A_{j-1}$. Each scalar class has $q-1$ representatives before the selection, so

$$
 Q=\binom rj\frac{(q-1)^j+(q-1)(-1)^j}{q(q-1)},\qquad
 \lim_{r\to\infty}\frac{\ln Q}{r}
   =L= -x\ln x-(1-x)\ln(1-x)+x\ln(q-1).
$$

As $x\downarrow0$, $L/(xu)\to2$ since $\ln(q-1)=u-\ln u+O_\eta(1)$. Shrink $p$ so that $(1-\eta)L>\kappa xu$ and $L\le3xu$. Then $qL<\eta/2$.

An ordered vertex has a pair of labels $(a_i,b_i)$. Color $i<j'$ red precisely when $a_i\cdot b_{j'}=0$. The first $r$ vertices have labels $(e_i,e_i)$, using the standard basis. They form a red clique $C$. For each of the next $n=\lfloor Q^{1-\eta}\rfloor$ vertices draw $b_i$ uniformly from $B$, and draw $a_i$ uniformly subject to $a_i\cdot b_i\ne0$. Draw the pairs independently. The use of ordered vector pairs and the triangular rank certificate is inspired by Bradač’s polarity construction. [Bradač, *Off-diagonal Ramsey numbers*, §§2–3](https://arxiv.org/html/2605.28793v3)

On any red clique, the matrix $(a_i\cdot b_{j'})$ in vertex order is lower triangular with nonzero diagonal. Hence its columns $b_{j'}$ are linearly independent. If a red $r$-clique uses an outside vertex, let $S\subsetneq[r]$ index its core vertices. Its outside columns vanish on $S$ and have coordinate sum zero. All its columns, including the selected $e_i$, therefore belong to the proper hyperplane $\sum_{h\notin S}z_h=0$. This contradicts independence. Consequently $C$ is the only red $r$-clique, and the rank bound also excludes a red $K_{r+1}$.

## Excluding large blue cliques

It suffices to exclude blue $s$-cliques entirely outside $C$, for $s=r-1$, since a blue clique uses at most one core vertex. On $s$ prescribed outside positions first take the $a_i$'s uniformly and independently in all of $\mathbb F_q^r$, independently of the $b_i$'s. Restoring their diagonal conditions increases any probability by a factor at most $(1-1/q)^{-s}$.

Process the positions in order. Let $D\subseteq B$ consist of columns having nonzero pairing with every earlier row. The next sampled column must belong to $D$, with probability $|D|/Q$. For the independent next row $a$, the indicators of $a\cdot b=0$ for distinct $b\in D$ are pairwise independent, each of mean $1/q$, because the two columns are linearly independent. When $D\ne\varnothing$, Chebyshev's inequality gives

$$
 \Pr\!\left(\#\{b\in D:a\cdot b=0\}<|D|/(2q)\right)
 \le 4q/|D|.
$$

Call such a row bad. The conditional probability that the column qualifies and the row is bad is at most $4q/Q$. A good row leaves at most $(1-1/(2q))|D|$ eligible columns. An empty $D$ ends the candidate clique. For a prescribed pattern with $g$ good rows, the good steps alone incur the product of the successive column-probability bounds $(1-1/(2q))^{0+1+\cdots+(g-1)}$. The bad steps each incur the bound $4q/Q$. The expected number of outside blue $s$-cliques is therefore at most

$$
 n^s(1-1/q)^{-s}
 \sum_{g=0}^s\binom sg(4q/Q)^{s-g}
                  \exp[-g(g-1)/(4q)] .
$$

With $s=r-1$ and $y=g/r$, the logarithm of each term including the prefactor, divided by $r^2$, is at most
$$
 (y-\eta)L-\frac{y^2}{4q}+o(1)
 \le qL^2-\eta L+o(1)<-\eta L/2+o(1).
$$
The error is uniform in $g$, since $q,x,\eta$ are fixed and $\binom sg\le2^s$. The expectation tends to zero. Some realization thus has no blue $K_r$ anywhere and has $T=1$.

## The contribution from outside centers

Every outside column has exactly $j$ nonzero coordinates. Its vertex therefore has precisely $j$ blue edges into the red core. With this center the noisy star completes $C$ with probability $p^j(1-p)^{r-j}$. Summing over the $n$ outside centers gives

$$
 \frac{mE_p(G)}{2^r I(G)}\ \ge\ n p^j(1-p)^{r-j}.
$$

The lower limit of its logarithm divided by $r$ is at least
$$
 (1-\eta)L+x\ln p+(1-x)\ln(1-p)
 >(\kappa-1/\alpha)xu-2p .
$$
Here $x=p^\alpha$ and $p<1/2$. Since $u\to\infty$, $p=o(x)$, and $\kappa>1/\alpha$, the last expression exceeds $2x$ for all sufficiently small $p$. At each such fixed $p$ the claimed bound follows for every sufficiently large $r$.
