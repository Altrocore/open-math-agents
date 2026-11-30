# How many new vertices can share a neighborhood in a Ramsey extension?

Let $R(a,b)$ force a red $K_a$ or a blue $K_b$, and let $M_k=R(k,k)-1$. A seed is an induced coloring with no monochromatic $K_k$. The signature of an outside vertex is the string of edge colors from that vertex to the seed. A template is any red-blue string indexed by the seed. Distance counts coordinates with different colors.

## A bound for every template

Suppose a coloring with no monochromatic $K_t$, where $t=k+s$, contains a seed $S$ of order $M_k-q$. Fix integers $s\ge 1$, $1\le u\le k-2$, $q,e\ge 0$. If
$$
                    q+2(s+u)e < M_{u+1},
$$
then **at most $R(s+u,t)-1$ outside vertices have signatures within distance $e$ of any given template.** The center can be arbitrary and the count includes repeated signatures.

To prove this, write $a=s+u$. If a ball contains $R(a,t)$ vertices, it contains a red $K_a$, since it has no blue $K_t$. By exchanging colors it also contains a blue $K_a$. Delete from $S$ all coordinates where any vertex of either selected clique disagrees with the center. At most $2ae$ coordinates disappear. Split the remaining seed by the template into its red part $A$ and blue part $B$.

There must be either a red $K_{k-u}$ in $A$ or a blue $K_{k-u}$ in $B$. Otherwise adjoin a fresh coloring on $M_{u+1}$ vertices with no monochromatic $K_{u+1}$ to this remaining seed. Give all new edges to $A$ red and all new edges to $B$ blue. In either color a clique meeting both old and new vertices has at most $(k-u-1)+u=k-1$ vertices. The whole coloring still avoids a monochromatic $K_k$ and has more than $M_k$ vertices, contradicting the definition of $M_k$. Now combine the forced clique in $A$ or $B$ with the corresponding previously selected exterior clique. All cross edges have the required color and the total is $(k-u)+a=t$. This proves the bound. The complete finite Hamming-ball implication, including the deletion count, has been checked with Lean 4.33.1. Its inputs are the finite forcing properties and avoiding colorings in the statement. [Lean proof](RobustSignature.lean)

For an extremal seed and exact signatures, take $q=e=0$ and $u=1$. The resulting upper bound $R(s+1,k+s)-1$ on a single signature is **sharp for every extremal seed**. Attach a coloring of this order avoiding red $K_{s+1}$ and blue $K_t$, with every edge to the seed red. A mixed red clique then has at most $s+k-1=t-1$ vertices, and every outside vertex has the same signature.

In fact one can compute the largest possible multiplicity of **each** exact template if the host may be chosen. Write $p$ for the largest red clique in the template's red part of the seed and $b$ for the largest blue clique in its blue part, with maximum zero in an empty part. The answer is $R(t-p,t-b)-1$. A red clique on $t-p$ copies, or a blue clique on $t-b$ copies, would extend the corresponding seed clique to size $t$. Conversely one can fill the copies with a coloring avoiding precisely those two clique sizes. Every monochromatic clique using both copies and seed then has at most $t-1$ vertices.

Lean 4.33.1 checks the universal exact-signature upper bound and the upper bound for a specified template, using the corresponding finite Ramsey forcing properties. Both use only the standard library. The matching lower construction is the written argument above. [Lean source](ExactSignature.lean)

Write $H$ for the number of outside vertices and $B_0=R(a,t)-1$. Greedily select one outside vertex and remove all remaining vertices in the radius-$e$ balls about its signature and its color complement. Each step removes at most $2B_0$ vertices. This leaves a selection of at least $\lceil H/(2B_0)\rceil$ vertices whose signatures have pairwise distances strictly between $e$ and $|S|-e$. Thus any two chosen vertices differ on more than $e$ old vertices and agree on more than $e$ others.

There is also a rank bound. Encode red by one and blue by zero in the binary matrix of edges from the exterior to $S$. After changing at most $e$ entries in **each** row, every resulting row has multiplicity at most $B_0$, since its originals belonged to a single radius-$e$ ball. Hence the modified matrix still has at least $H/B_0$ distinct rows and rank at least $\log_2(H/B_0)$ over $\mathbb F_2$, for $H>0$.

One can also ask for seed vertices that successively distinguish many exterior vertices. At a ten-percent increase in clique size, a near-extremal seed with at least $cM_k$ outside vertices admits a binary decision tree of depth $\lfloor k/30000\rfloor$, with both answers represented by a fixed positive fraction at every split. [Proof and constants](ADAPTIVE_EXTENSION.md)

## A quantitative consequence at actual Ramsey orders

Take $s=\lfloor k/10\rfloor$, $t=k+s$, $u=\lfloor k/2000\rfloor$ and $E=\lfloor\exp(k/10000)\rfloor$. For sufficiently large $k$, any seed with $q\le E$ satisfies the hypothesis at $e=E$. Indeed the classical random-coloring bound gives $M_{u+1}\ge 2^{(u-O(1))/2}$, and $\ln(2)/4000>1/10000$.

The Erdős–Szekeres binomial bound gives $B_0\le\binom{s+u+t-2}{s+u-1}$. With $h(x,y)=(x+y)\ln(x+y)-x\ln x-y\ln y$, we have
$$
 \limsup_{k\to\infty}\frac{\ln B_0}{k}
 \le h(201/2000,2200/2000)<\frac{998}{2000}\ln2 .
$$
The strict inequality is the exact integer comparison $2401^{2401}<2^{998}201^{201}2200^{2200}$. Since $M_k\ge 2^{(k-O(1))/2}$ and $\ln2/1000>1/2000$, every such ball has size at most $M_k\exp(-k/2000)$ eventually. The two constant-color templates bound the number of outsiders having at most $E$ edges to the seed in either color by twice this quantity. [Bradač, introduction, for the classical binomial bound](https://arxiv.org/html/2605.28793v3)

For a set of indices $k$ of **lower natural density greater than $1/400$**, the actual orders satisfy
$$
                      M_{\lfloor1.1k\rfloor}\ge M_k\exp(0.03k).
$$
Here is an averaging proof. Let $f(k)=\ln M_k$ and $d_j=f(j)-f(j-1)$ for $j\ge3$. Monotonicity gives $d_j\ge0$. The classical bounds $2^{(k-O(1))/2}\le M_k\le4^k$ give $D_k=(f(\lfloor1.1k\rfloor)-f(k))/k\le(17/10)\ln2+o(1)$. In $\sum_{k=2}^n D_k$, every $d_j$ with $3\le j\le n$ appears with weight
$$
        \sum_{\lceil10j/11\rceil\le k<j}\frac1k
              =\ln(11/10)+O(1/j).
$$
All omitted terms are nonnegative. Divide by $n$, use $\sum_{j=3}^n d_j/j=O(\ln n)$ by summation by parts and $f(j)=O(j)$ and $\liminf f(n)/n\ge(\ln2)/2$ to get a lower limiting average of at least $\ln(11/10)(\ln2)/2>0.03$. Bounding $D_k$ by $0.03$ below the cutoff and by its uniform upper bound above the cutoff gives lower density at least
$$
        \frac{\ln(11/10)(\ln2)/2-0.03}{(17/10)\ln2-0.03}>\frac1{400}.
$$
The final numerical comparison is checked by rational enclosures for the logarithms. [Finite certificate](verify_extension_growth.py) · [Erdős's random-coloring bound](https://doi.org/10.1090/S0002-9904-1947-08785-1)

On these indices, take **any** largest $K_t$-avoiding coloring in both colors. If it contains an induced $K_k$-avoiding seed of order at least $M_k-E$ in both colors, the exterior of **each** such seed contains at least $\exp(0.03k)$ vertices that pairwise agree and differ on more than $E$ seed coordinates. Indeed $H\ge M_k(\exp(0.03k)-1)$, so the bound $H/(2B_0)$ above exceeds $\exp(0.03k)$ eventually. Even after changing $E$ coordinates in each exterior row, the cut matrix has binary rank at least $0.03k/\ln2$. These conclusions apply conditionally on the seed being present. The existence of the fast-growing indices follows without a nesting hypothesis.

## An unconditional bound across every maximal seed

Here the seed can be any **inclusion-maximal** induced $K_k$-avoiding set in the given host. Such sets always exist. Their orders can be smaller than $M_k$ by an arbitrary amount permitted by the host.

Let $r=k-1$, let $0\le 2e\le r$, and fix any template. The number of exterior vertices in its radius-$e$ ball is at most
$$
       \binom{r}{2e}\bigl(R(s+1+2e,t)-1\bigr).
$$
For a nonempty ball choose a vertex $x$ in it. By maximality $S\cup\{x\}$ contains a monochromatic $K_k$ through $x$. Its other $r$ vertices form a clique $T$ to which $x$ sends the matching color. All other vertices in the ball disagree with $x$ on at most $2e$ positions of $T$. Cover the disagreements by a set $D\subseteq T$ of exactly $2e$ positions. Any vertices covered by a fixed $D$ see the remaining $r-2e$ vertices in the matching color. Among them a clique of that color of size $s+1+2e$ would complete a $K_t$, while the opposite color already avoids $K_t$. The bound follows by summing over $D$. Lean checks this count for every actual one-vertex-maximal seed and every template, including repeated signatures. [Maximal-seed proof](MaximalSignature.lean)

At $s=\lfloor k/10\rfloor$ and $e=\lfloor k/200000\rfloor$, the right side is at most $M_k\exp(-k/2000)$ eventually. Its upper exponential rate is at most $h(0.10001,1.1)+10^{-5}(1+\ln100000)<0.3457$, by the same estimates as in the query-tree calculation. This is less than $(\ln2)/2-1/2000$. [Rational bounds](verify_extension_growth.py)

Consequently at the fast indices above, **every** largest $t$-avoiding coloring, across **each** of its inclusion-maximal $k$-avoiding seeds, has at least $\exp(0.03k)$ exterior signatures pairwise agreeing and disagreeing on more than $\lfloor k/200000\rfloor$ seed vertices. Indeed $|S|\le M_k$ suffices for the earlier count of exterior vertices, and the same greedy deletion of two balls applies. The binary rank across each such cut remains at least $0.03k/\ln2$ after that many arbitrary bit changes per exterior row. The exponential error tolerance in the previous section uses the stronger hypothesis on the seed's order.

On the Paley coloring of order 17, all 272 triangle-avoiding seeds of size five give distinct signatures to all twelve exterior vertices. There are also 204 inclusion-maximal seeds of size four. Of these, 68 distinguish all thirteen exterior vertices and 136 give ten distinct signatures, each occurring at most twice. [Enumeration](verify_extension_growth.py)

### What low rank would imply for the limit

For **every** sufficiently large $k$, if the binary rank across one of these cuts in a largest $t$-avoiding coloring can be reduced to at most $k/20$ by changing at most $e=\lfloor k/200000\rfloor$ entries per row, then the actual orders satisfy
$$
                 M_k\ge (1-\exp(-k/2000))M_t.
$$
Indeed rank at most $k/20$ permits at most $2^{k/20}$ distinct edited rows. Each accounts for at most $\exp(0.3457k)$ original rows for sufficiently large $k$, by the strict entropy bound above. Hence $H\le\exp((0.3457+(\ln2)/20)k)$. The classical lower bound $M_t\ge 2^{(t-O(1))/2}$ gives $H/M_t\le\exp(-k/2000)$ eventually, since $(\ln2)/2-0.3457>1/2000$. Now $M_k\ge |S|=M_t-H$.

If such cuts occur for infinitely many $k$, then $f(t)-f(k)=o(1)$ along those indices. With $f(j)=\ln M_j$, $t/k\to1.1$ and $\liminf f(t)/t\ge(\ln2)/2$, this yields
$$
       \limsup_j\frac{f(j)}j-\liminf_j\frac{f(j)}j\ \ge\ \frac{\ln2}{20}.
$$
Indeed $f(k)/k-f(t)/t=(t/k-1)f(t)/t-o(1)$. Thus convergence requires rank greater than $k/20$ on every sufficiently large such cut, even after editing the indicated number of entries per row. Whether cuts of low enough rank occur infinitely often is unknown.

### The low-rank obstruction is impossible for vertex-transitive extremizers

Let $G$ be a largest $t$-avoiding coloring on $N=M_t$ vertices and let $S$ be any induced $k$-avoiding set. Write $Y=V(G)\setminus S$, $r=t-1$ and $s=t-k$. A monochromatic clique of size $r$ exists. Indeed, cloning one vertex and making the twin edge red would otherwise avoid a red $K_t$ as well as a blue $K_t$. Every such $r$-clique meets $Y$ in at least $s$ vertices.

For any probability law on monochromatic $r$-cliques, write $p_v$ for the probability of including $v$. Then $s\le \sum_{v\in Y}p_v\le |Y|\max_v p_v$. In particular, if $G$ is vertex-transitive under color-preserving automorphisms, take a uniform automorphic image of one fixed $r$-clique. Every vertex has inclusion probability $r/N$ and hence
$$
                    |Y|\ge \frac{s}{t-1}N.
$$
The same conclusion holds for any family of top cliques with equal vertex incidence. More generally, a law with $\max_v p_v\le A_k r/N$ gives $|Y|\ge sN/(A_k r)$. If $t=\lfloor 1.1k\rfloor$ and $\ln A_k=o(k)$, the exterior has size at least $\exp((0.55\ln2-o(1))k)$. Across every inclusion-maximal seed, the radius-$\lfloor k/200000\rfloor$ bound above thus gives binary rank greater than $k/20$ for all sufficiently large $k$, even after the allowed changes to every row. This applies at **every** sufficiently large index where the larger extremizer is vertex-transitive, including any Cayley extremizer. No growth-rate assumption is needed.

Lean checks the finite clique incidence inequality for arbitrary families with a multiplicity bound and the sharper $Ns\le |Y|r$ for positive regular incidence. The asymptotic application above combines this lemma with the earlier ball bound and the written averaging argument. [Lean proof](CliqueIncidence.lean)

There are non-vertex-transitive examples with regular incidence. A 42-vertex coloring from McKay's catalogue avoids monochromatic $K_5$ and has red degrees 19 through 22. In **each** color one can select a multiset of 21 four-cliques so that every vertex belongs to exactly two. Thus any set avoiding four-cliques of even one prescribed color omits at least 11 vertices. This example uses an explicit coloring on 42 vertices, with no assumption about $R(5,5)$. [Finite certificates](verify_twin_growth.py) · [Graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

There is also a finite restriction on asymmetric hosts. Let $O$ run through the vertex orbits of the color-preserving automorphism group. For every monochromatic $r$-clique $C$,
$$
                   \sum_O |C\cap O|\frac{|Y\cap O|}{|O|}\ge s
$$
by averaging $|g(C)\cap Y|$ over $g$. The contribution from orbits of size greater than $r|Y|$ is strictly less than one when any such orbit meets $C$, and zero otherwise. Hence every $C$ has at least $s$ vertices in orbits of size at most $r|Y|$. In the proposed low-rank example $|Y|\le Ne^{-k/2000}$, so every top clique has at least $s$ vertices in orbits of size at most $(t-1)Ne^{-k/2000}$. This leaves asymmetric extremizers as possible witnesses.

### Comparing two colorings on almost the same vertices

The exclusion also detects changes to the colors of old edges. Let $F$ be any $k$-avoiding coloring embedded by an arbitrary injection of its vertices into the vertex set of $G$. Write $d=N-|V(F)|$ for the number of unused vertices. Among pairs in the image, let $J$ be the graph of edge-color disagreements. If $G$ has regular top-clique incidence, every vertex cover $D$ of $J$ satisfies
$$
                   |D|+dge sN/r .
$$
Indeed the image outside $D$ induces the same coloring in both graphs and avoids monochromatic $K_k$. In particular $J$ has a matching of size at least $(sN/r-d)/2$, since the endpoints of a maximal matching cover every edge. Even when the two orders are almost equal, a small number of vertex edits cannot identify the two colorings.

One obtains an edge count when the color-preserving group is vertex-transitive and transitive on the edges of one color $c$. Write $e_c$ for the total number of such edges. Translate a fixed $c$-colored $r$-clique uniformly and call its image $C$. A clique of this color through each vertex exists by cloning that vertex with twin edge $c$ and using maximal order. Each $c$-edge of $G$ belongs to $C$ with probability $\binom r2/e_c$. On $C$ the unused vertices and a choice of one endpoint from each flipped $c$-edge cover enough vertices to leave at most $k-1$. Averaging gives
$$
  |\{uv\in J:G(uv)=c\}|\ ge\ \frac{e_c}{\binom r2}\left(s-\frac{rd}{N}\right).
$$
If each color has one edge orbit, choose the denser color, so $e_c\ge\binom N2/2$. For $t=\lfloor1.1k\rfloor$ and $d=o(N)$, every such identification has at least $(10/121-o(1))N^2/(2k)$ disagreements. This applies to any mapping of the smaller coloring's vertices, whether or not the two colorings admit a common induced seed.

## What consecutive thresholds recover about the Ramsey root

Fix any integer error budgets $e_k\ge0$ with $e_k/k\to0$. In every largest $(k+1)$-avoiding coloring, take any inclusion-maximal $k$-avoiding seed. Change at most $e_k$ entries in each exterior signature. Let $Q_k$ be the minimum number of distinct resulting rows over **all** these hosts, seeds and edits, and let $P_n=\max_{2\le k<n}Q_k$. Then
$$
                   \ln P_n=\ln M_n+o(n).
$$
Thus the running maxima of these neighborhood counts have exactly the same lower and upper exponential growth rates as the diagonal Ramsey numbers. In particular, for every $\epsilon>0$ there are infinitely many **consecutive thresholds** $k,k+1$ at which every extremizer and every maximal seed retain at least $2^{(1/2-\epsilon)k}$ distinct exterior signatures after arbitrary allowed errors. Every edited cut then has binary rank at least $(1/2-\epsilon)k$.

To prove this, every exterior contains at least $M_{k+1}-M_k$ vertices. For large $k$ the maximum multiplicity of any edited row is at most
$$
 B_k=\binom{k-1}{2e_k}\big(R(2+2e_k,k+1)-1\big).
$$
This is the maximal-seed ball bound at $s=1$. The binomial Ramsey upper bound gives $R(2+2e_k,k+1)\le\binom{k+1+2e_k}{1+2e_k}$. Both binomial factors have logarithm $o(k)$, using $\binom ab\le(ea/b)^b$ for $b>0$. For the finitely many early indices where $2e_k>k-1$ use $B_k=M_{k+1}$. Hence $M_{k+1}-M_k\le B_kQ_k$, and summing gives
$$
              M_n\le M_2+P_n\sum_{k=2}^{n-1} B_k,\qquad P_n\le M_n.
$$
The sum has logarithm $o(n)$, proving the claim. When $e_k=0$ one has $B_k=k$ exactly as a valid bound, giving the explicit $P_n\ge (M_n-M_2)/(\binom n2-1)$. For the infinite-subsequence statement, $M_n\ge 2^{(n-O(1))/2}$. If all sufficiently large $Q_k$ were less than $2^{(1/2-\epsilon)k}$ for some $0<\epsilon<1/2$, the same upper bound up to a fixed constant would hold for $P_n$, contradicting its growth. Lean checks the finite maximal-seed ball inequality and the telescoping inequality from the one-step bounds. The logarithmic and subsequence deductions above are written proofs. [Maximal-seed ball theorem](MaximalSignature.lean) · [Finite telescoping theorem](CliqueIncidence.lean)

In particular the candidate answer $\sqrt2$ holds if and only if, for each $\epsilon>0$ and all sufficiently large $k$, **some** largest $(k+1)$-avoider has a maximal $k$-avoiding seed with at most $2^{(1/2+\epsilon)k}$ distinct exterior signatures after the chosen edits. The forward implication follows directly from $Q_k\le M_{k+1}$. The converse applies the running-maximum identity and the classical lower bound. This gives an explicit sufficient target on a single extremizer per index. No bound of this strength is established here.

The consecutive-threshold conclusion holds on a set of **positive lower density**. Let $D>1$ be a fixed upper bound for $M_{k+1}/M_k$; Conlon, Fox and Sudakov give such a constant for the Ramsey numbers, which implies one for $M_k$. Fix $0<c<(\ln2)/2$ and let $F_c$ consist of the indices with $\ln(M_{k+1}/M_k)\ge c$. Summing these increments through $n$ and using $\ln M_n\ge ((\ln2)/2-o(1))n$ gives
$$
  \underline{\mathrm{dens}}(F_c)\ \ge  \frac{(\ln2)/2-c}{\ln D-c}>0 .
$$
At every such index, **each** maximal seed in **each** genuine upper extremizer has at least $(1-e^{-c})M_{k+1}$ exterior vertices. Under any per-row error budget $e_k=o(k)$, every edited row has multiplicity at most $B_k=\exp(o(k))$. Thus even the Shannon entropy of the edited signature of a uniformly random exterior vertex is at least $\ln M_{k+1}-o(k)$, since its largest atom is at most $B_k/[(1-e^{-c})M_{k+1}]$. In particular every such cut has at least $2^{(1/2-o(1))k}$ distinct signatures on this common positive-density set. The density bound uses an unspecified absolute $D$. [Conlon, Fox and Sudakov, after Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf#page=14)

### An exact maximum with two exterior neighborhoods

For $k\ge3$ the largest $(k+1)$-avoiding coloring that admits a maximal $k$-avoiding seed with at most two distinct exterior rows has order exactly $M_k+2k$. This remains sharp under both additional requirements of vertex saturation and raw binary cut rank one. Indeed each nonempty row class has a matched monochromatic $(k-1)$-clique in the seed by maximality. Every edge within the class must have the opposite color and the class has at most $k$ vertices. The two uniform blocks of $k$ vertices in the construction below attain equality.

For saturation, call the red-linked blue $K_k$ block $X$, and the blue-linked red $K_k$ block $Y$. Any attempted new vertex has a matched red or blue $(k-1)$-clique on the original seed, because that seed has order $M_k$. In the red case a red neighbor in $X$ closes a red $(k+1)$-clique; if there is none, all of $X$ closes a blue one. The blue case uses $Y$. At $k=3$ the finite check exhausts all 2,048 attempted extensions of this sharp eleven-vertex example. [Certificate](verify_extension_growth.py)

A class with exactly $k$ exterior vertices has a constant signature: it is a monochromatic $K_k$, and any seed vertex sending it that same color would create a forbidden clique. Only the two constant signatures can therefore attain $k$. If $Q$ distinct rows occur the exterior has at most $(k-1)Q+2$ vertices. Tatarevic proved $M_{k+1}-M_k\ge4k$ for $k\ge5$. Combining the two bounds forces **at least five** exterior signatures across every inclusion-maximal seed in every genuine upper extremizer at these indices. The local Lean replay checks the signature and counting lemmas; the numerical increment is taken from Tatarevic's paper. [Signature-class proof](ConsecutiveClasses.lean) · [Tatarevic, *A constructive two-parameter Ramsey increment*](https://arxiv.org/abs/2608.06531)

There is also a sufficient target involving only the size of a seed containing a red and a disjoint blue $(k-1)$-clique. Finding such a maximal seed on at most $(5/2+o(1))k$ vertices in one upper extremizer at every large index would prove the $\sqrt2$ endpoint. Every true upper extremizer contains maximal seeds with these two cliques, and every such seed already requires at least $(5/2-o(1))k$ vertices. [Proof and finite example](BALANCED_SEEDS.md)

## A vertex-saturated example at every index and the exact scale of small rank

Vertex saturation means that every way of adjoining one vertex creates a forbidden clique. For any vertex-saturated coloring with red and blue clique caps $a,b$, join a blue $K_b$ to the entire coloring in red. The new caps are $a+1,b$, and the result is vertex-saturated for these caps. Indeed a proposed new vertex already creates a blue $K_{b+1}$ or a red $K_{a+1}$ together with old vertices. In the latter case a red neighbor in the joined block extends that clique, while absence of such a neighbor gives a blue $K_{b+1}$ with the entire block. Cap attainment follows by cloning a vertex in either color. Exchanging colors gives the other increment. The minimum possible order of a saturated coloring with caps $a,b$ is known to equal $ab$. The construction here keeps the original coloring and preserves the difference between its order and $ab$ at each step. [Damásdi et al., Theorem 1](https://arxiv.org/abs/2004.06097)

Start from any largest $k$-avoider and raise both caps from $k-1$ to $t-1$. Each increment adds exactly the change in the product of the caps. The resulting vertex-saturated $t$-avoider has order
$$
                M_k+(t-1)^2-(k-1)^2 .
$$
The original seed is inclusion-maximal and its cut has binary rank exactly one. Every exterior row is constant, and both colors occur among the rows. Raw rank zero is impossible around a nonempty $k$-avoiding seed in any vertex-saturated $t$-avoider when $t>k$: all cut edges would have one color, while a top clique of the other color through a seed vertex must contain an exterior vertex. For $k=3,t=4$, the construction extends the five-cycle to ten vertices; the finite check exhausts all 1,024 one-vertex extensions. [Certificate](verify_twin_growth.py)

Fix $t=\lfloor1.1k\rfloor$ and let $L_k$ be the largest order of a vertex-saturated $t$-avoider with an inclusion-maximal $k$-avoiding seed whose cut can be made to have binary rank at most $k/4000$ after at most $\lfloor k/200000\rfloor$ arbitrary changes per exterior row. For all sufficiently large $k$,
$$
  M_k+(t-1)^2-(k-1)^2\ \le\ L_k\ \le\ M_k(1+e^{-k/2000}).
$$
The lower bound is the saturated construction. For the upper bound each of at most $2^{k/4000}$ edited rows occurs in at most $\exp(0.3457k)$ original rows by the ball bound for maximal seeds. Their total divided by $M_k$ is at most $e^{-k/2000}$ eventually, since $0.3457+(\ln2)/4000+1/2000<(\ln2)/2$ and $M_k\ge 2^{(k-O(1))/2}$. The upper estimate holds even without saturation. In particular the logarithmic cost of this rank restriction, $\ln(M_t/L_k)$, differs from the actual logarithmic growth $\ln(M_t/M_k)$ by at most $e^{-k/2000}$.

The larger rank threshold $k/20$ also characterizes a window of subexponential growth. Along **any** sequence of indices tending to infinity, the following are equivalent.

1. $\ln(M_t/M_k)=o(k)$.
2. There are vertex-saturated $t$-avoiders of order $M_t e^{-o(k)}$ with a maximal $k$-avoiding seed of raw cut rank one.
3. There are $t$-avoiders of order $M_t e^{-o(k)}$ with a maximal $k$-avoiding seed of edited rank at most $k/20$, using the same per-row budget.

The construction gives the first implication, and the second is immediate. For the converse, the entire exterior has size at most $\exp((0.3457+(\ln2)/20)k)$, an exponentially small fraction of $M_t$ since $0.3457+(\ln2)/20<0.55\ln2$. It is also an exponentially small fraction of the stated host order. The remaining seed has order at most $M_k$, yielding the first condition. Such a sequence would force a gap of at least $(\ln2)/20$ between the upper and lower limits of $\ln(M_j)/j$. Establishing a sequence with the requisite host order remains open. Saturation and raw rank one alone occur at every index.

## How far uniform extensions reach

For $k\ge3$ and $s\ge1$, set $A=R(s+1,k+s)-1$ and $B=R(s+1,k)-1$. Every extremal seed extends to a $K_{k+s}$-avoiding coloring in both colors on $M_k+A+B$ vertices, where each added vertex sees the seed in just one color. In particular
$$
                 M_{k+s}-M_k\ge A+B.
$$
Use $A$ vertices $X$ avoiding a red $K_{s+1}$ and a blue $K_{k+s}$, and $B$ vertices $Y$ avoiding a red $K_k$ and a blue $K_{s+1}$. Color all seed–$X$ and $X$–$Y$ edges red, and all seed–$Y$ edges blue. Every red clique touching more than one block lies in $S\cup X$ or $X\cup Y$ and has order at most $k-1+s$. Every blue clique touching more than one block lies in $S\cup Y$ and obeys the same bound. This is an application of the classical off-diagonal joining construction. [Burr, Erdős, Faudree and Schelp](https://users.renyi.hu/~p_erdos/1989-21.pdf)

Conversely, the exact-signature bound permits at most $2A$ added vertices if their edges to the seed are uniform. For fixed $s$, the lower and upper bounds are asymptotic to $2R(s+1,k)$. Indeed, Pascal recursion gives $A-B\le sR(s,k+s)=O_s(k^{s-1})$ and for fixed $s\ge2$ Bradač's bound gives $B\gg_s k^s/(\ln k)^{2s-2}$. For $s=1$, the restricted maximum is exactly $2k$. Take $X$ a blue $K_k$ and $Y$ a red $K_k$, join $S$ to them as before, and color $X$–$Y$ red except on a blue perfect matching. No vertex of $X$ is red to all of $Y$; no vertex of $Y$ is blue to all of $X$. No mixed monochromatic clique contains a vertex from all three blocks. [Bradač, Theorem 1.1](https://arxiv.org/html/2605.28793v3)

If $s\to\infty$ with $s=o(k)$, Bradač's Theorem 1.3 and the binomial upper bound give $\ln A,\ln B=(1+o(1))s\ln(k/s)$. Thus one of the $s$ successive differences of the actual sequence between $M_k$ and $M_{k+s}$ is at least $(A+B)/s$. Even $2A$ is $\exp(o(k))$ in this regime. The upper bound controls the uniform extension model. General growth across two prescribed indices and the limit of $R(k,k)^{1/k}$ remain open. [Bradač, Theorem 1.3](https://arxiv.org/html/2605.28793v3)
