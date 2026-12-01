# Comparing diagonal Ramsey numbers using two monochromatic cliques

Write $M_k=R(k,k)-1$. Take a red–blue coloring $G$ on $n$ vertices with no monochromatic $K_k$. Let $m_j(G)$ be the largest order of an induced subgraph with no monochromatic $K_j$. Write $P=2e_R(G)/n^2$, the probability that two independently sampled vertices form a red edge. The usual red edge density differs from $P$ by at most $1/n$.

**Theorem.** For each fixed $a>0$, uniformly for $n\ge e^{ak}$ and $1\le t=o(k)$,
$$
 \left(\frac{m_{k-t}(G)}n\right)^{1/t}
 \ge P(1-P)-O_a((t-1)/k)-O_a(e^{-c_a k})
$$
for a constant $c_a>0$. Only the density of the original graph occurs. In particular, along balanced true extremizers ($P\to1/2$, $n=M_k$), the geometric mean of the $t$ consecutive ratios $M_j/M_{j-1}$ ending at $k$ is at most $4+o(1)$. The unconditional random-coloring bound permits any fixed $a<\log(2)/2$ at true extremal order.

Approaching equality has a structural consequence. If $P$ stays in a compact subinterval of $(0,1)$ and the left side is at most $P(1-P)+o(1)$, then uniformly for all vertex sets $S,T$,
$$
 \left|\sum_{x\in S, y\in T}(H_{xy}-P)\right|=o(n^2),
$$
where $H$ is the symmetric red adjacency matrix with zero diagonal. The same conclusion holds if $M_{k-t}$ replaces $m_{k-t}(G)$ in this hypothesis. In particular, near equality over a growing window forces the original graphs to be quasirandom in cut discrepancy. For a strong one-step mixed-neighborhood comparison see [Wigderson, Section 4](https://ywigderson.math.ethz.ch/math/static/VertexDeleted.pdf).

## Choosing two cliques using a weighted average

All expectations below use independent uniform vertices unless a variable is held fixed. Write $Hg(z)=\mathbb E_x H_{zx}g(x)$, $d=H1$, $h=d-P$. For a centered real function $f$ with $|f|\le1$, give the two endpoints densities $1+f$ and $1-f$. Set $A_{xy}=\mathbb E_z H_{xz}(1-H_{yz})$, temporarily counting the diagonal as blue. Then
$$
 Q(f)=\mathbb E_{x,y}(1+f(x))(1-f(y))A_{xy}
 =P(1-P)-\mathbb E h^2+\mathbb E fh+\mathbb E(Hf)^2.                 \tag{1}
$$
Indeed averaging first over the endpoints yields $(d+Hf)(1-d+Hf)$ at $z$. Symmetry gives $\mathbb E Hf=\mathbb E fd=\mathbb E fh$. In particular $Q(h)\ge P(1-P)$. Lean checks the factorization and identity (1) for normalized finite vertex weights. [Formal identity](MixedDegreeWeights.lean)

Let $L\ge1$, $D=R(L,k)$ and $D+L\le n$. For any real score $w_{xy}$ with range of length $B$, there are disjoint red and blue $L$-cliques $C,E$ whose mean score over $C\times E$ is at least its tilted mean minus $2B(2D+L)/n$. To see this, rank $x$ by its $(1-f)$-weighted row mean. Each of the first $D$ has score at least the overall tilted mean minus $2BD/n$, since their total $(1+f)$ probability is at most $2D/n$. They contain a red $L$-clique $C$. Rank the columns by their uniform means on $C$, exclude $C$, and take the best $D$ remaining. At most $D+L$ columns can beat the cutoff or have been excluded. Their $(1-f)$ mass is at most $2(D+L)/n$. The chosen columns contain a blue $L$-clique $E$. These arguments also apply with ties.

Apply the result to $A$, restore the genuinely loopless blue adjacency, at cost at most $1/n$, and match the cliques bijectively. A uniform matching has the same expected mean as $C\times E$, so some matching has mean mixed-neighborhood fraction at least $Q(f)-\delta$, where $\delta=(4D+2L+1)/n$. For each vertex $z$, let $K_z$ count matched pairs to which it sends red to the red endpoint and blue to the blue endpoint. Then $\mathbb E_z K_z/L\ge Q(f)-\delta$. The common neighborhood of $t$ chosen pairs avoids monochromatic $K_{k-t}$, by extending a putative clique by the corresponding $t$ roots. For $1\le t\le\min(L,k-2)$, the expected neighborhood over uniform $t$-subsets of pairs is
$$
 n\mathbb E_z\frac{\binom{K_z}t}{\binom Lt}
 \ \ge\ n\left(\frac{[L(Q(f)-\delta)-t+1]_+}{L-t+1}\right)^t.       \tag{2}
$$
For $K_z\ge t$, every factor in the binomial ratio is at least $(K_z-t+1)/(L-t+1)$. For smaller $K_z$ both sides of this pointwise bound vanish after truncation. Apply Jensen to the positive-part power.

Take $L=\lfloor\lambda k\rfloor$ with small fixed $\lambda>0$ such that $(1+\lambda)\log(1+\lambda)-\lambda\log\lambda<a$. The elementary binomial upper bound makes $D/n$ exponentially small. Equation (2) with $f=h$ proves the theorem.

For stability put $q=(m_{k-t}(G)/n)^{1/t}$. Equation (2) gives $Q(f)\le q+(t-1)/L+\delta$ for every admissible $f$. Assume $\eta\le P\le1-\eta$ and $q\le P(1-P)+o(1)$. With $f=h/(1-\eta)$, (1) gives $\eta\mathbb E h^2/(1-\eta)\le o(1)$. For arbitrary centered $f$, choose its sign so $\mathbb E fh\ge0$. Equation (1) now gives $\mathbb E(Hf)^2=o(1)$ uniformly. With $f=1_S-|S|/n$, the identity $(H-P)1_S=Hf+(|S|/n)h$ uses $P$ here as a constant kernel. Cauchy–Schwarz against $1_T$ proves the cut estimate.

## A nested family reaching one quarter of the forbidden size

Here is a quantitative application. Suppose $n\ge e^{1.2472k}$ and $.4999\le P\le.5001$. For every sufficiently large $k$, one ordering of the host gives nested induced subgraphs avoiding monochromatic $K_{k-t}$ for all integers $0\le t\le .265k$. The following are strict lower bounds for the lower limit of their orders raised to $1/(k-t)$ at $t=\lfloor uk\rfloor$. They therefore also bound the actual Ramsey roots there.

| Fraction $u$ removed from the forbidden size | Lower bound for the root |
|---:|---:|
| 0.005 | 3.4780 |
| 0.05 | 3.4429 |
| 0.10 | 3.3728 |
| 0.15 | 3.2591 |
| 0.19 | 3.1271 |
| 0.22 | 2.9920 |
| 0.25 | 2.7810 |
| 0.265 | 2.6042 |

The conclusion given the two displayed size and density hypotheses is unconditional. The density hypothesis follows from profile 481 for hosts at this size **if** the pinned CD3 bank theorem holds. Its density margin is $0.000099001$, leaving room for the distinction between sampling with and without replacement. Existence of infinitely many true extremizers at this size is open. [Density input and its provenance](RECORD_SAMPLING.md)

Take $L=\lfloor .8k\rfloor$, $b=.24994$ and $m=b/(1-b)$. The binomial bound again gives $D/n=e^{-\Omega(k)}$. Reweight the score to $w_{xy}=A_{xy}-b(d_x+1-d_y)$. Its tilted mean equals
$$
 P(1-P)-b-\mathbb E h^2+(1-2b)\mathbb E fh+\mathbb E(Hf)^2 .
$$
Choose $f=h/(1-2b)$, admissible since $1-2b=.50012$. Select $C,E$ as before, with $B\le1+2b$. Write $X_z=|N_R(z)\cap C|/L$, $Y_z=|N_B(z)\cap E|/L$, using actual edges. Restoring the missing blue loops costs at most $1/n$ in the average product and can only improve the negative degree term. We obtain
$$
 \mathbb E_z[X_zY_z-b(X_z+Y_z)]\ge P(1-P)-b-o(1)>0.00005 .
$$
The integrand is bounded above by one. Thus at least $0.00005n$ vertices satisfy $XY>b(X+Y)$. Retain those vertices. Each has $X,Y>m$, because $XY/(X+Y)\le X/(1+X)$ and likewise for $Y$.

For every retained vertex and $0\le v<m$,
$$
 (X-v)(Y-v)\ \ge \begin{cases}(2b-v)^2,&v\le b,\\ (1-v)(m-v),&b\le v<m.\end{cases}       \tag{3}
$$
Both factors increase when either coordinate increases. Minimize on the boundary $XY=b(X+Y)$ by decreasing one coordinate. There $4b^2\le XY\le m$. The lower bound follows from $(X+Y)^2\ge4XY$. The upper bound follows from $(1-X)(1-Y)\ge0$ and $X+Y=XY/b$. The product in (3) equals $XY(1-v/b)+v^2$ on the boundary, giving the two endpoints according to the sign of its coefficient.

Choose one unused root of each clique successively. For a surviving vertex at step $i$, the fraction of available root pairs that will retain it is exactly $(X-v)(Y-v)/(1-v)^2$ with $v=i/L$, since all $i$ selected roots of each color have the required adjacency. Averaging over independent uniform choices gives a pair retaining at least the fraction
$$
 F(v)=\begin{cases}((2b-v)/(1-v))^2,&v\le b,\\ (m-v)/(1-v),&b\le v<m.\end{cases}
$$
Choose such a pair at each step. All surviving sets are nested, and the set at step $t$ avoids monochromatic $K_{k-t}$. A single vertex order puts each of these sets in a prefix. One may use the whole host for the $t=0$ prefix.

For fixed $0<u<.8m$, the resulting lower limit of the root is at least
$$
 \exp\!\left(\frac{1.2472+.8\int_0^{u/.8}\log F(v)\,dv}{1-u}\right).
$$
This follows by a Riemann sum as $k$ tends to infinity. The initial fraction $0.00005$ contributes $o(1)$ to its normalized logarithm. The arithmetic check uses rational enclosures for logarithms to compare this expression directly with every rounded entry of the table. [Replay](verify_matched_transfer.py)

These comparisons control movement to earlier thresholds from a single host. Establishing the limit would require control between arbitrary low and high subsequences. Determining its value adds a further requirement.
