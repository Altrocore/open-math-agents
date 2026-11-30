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

## How far uniform extensions reach

For $k\ge3$ and $s\ge1$, set $A=R(s+1,k+s)-1$ and $B=R(s+1,k)-1$. Every extremal seed extends to a $K_{k+s}$-avoiding coloring in both colors on $M_k+A+B$ vertices, where each added vertex sees the seed in just one color. In particular
$$
                 M_{k+s}-M_k\ge A+B.
$$
Use $A$ vertices $X$ avoiding a red $K_{s+1}$ and a blue $K_{k+s}$, and $B$ vertices $Y$ avoiding a red $K_k$ and a blue $K_{s+1}$. Color all seed–$X$ and $X$–$Y$ edges red, and all seed–$Y$ edges blue. Every red clique touching more than one block lies in $S\cup X$ or $X\cup Y$ and has order at most $k-1+s$. Every blue clique touching more than one block lies in $S\cup Y$ and obeys the same bound. This is an application of the classical off-diagonal joining construction. [Burr, Erdős, Faudree and Schelp](https://users.renyi.hu/~p_erdos/1989-21.pdf)

Conversely, the exact-signature bound permits at most $2A$ added vertices if their edges to the seed are uniform. For fixed $s$, the lower and upper bounds are asymptotic to $2R(s+1,k)$. Indeed, Pascal recursion gives $A-B\le sR(s,k+s)=O_s(k^{s-1})$ and for fixed $s\ge2$ Bradač's bound gives $B\gg_s k^s/(\ln k)^{2s-2}$. For $s=1$, the restricted maximum is exactly $2k$. Take $X$ a blue $K_k$ and $Y$ a red $K_k$, join $S$ to them as before, and color $X$–$Y$ red except on a blue perfect matching. No vertex of $X$ is red to all of $Y$; no vertex of $Y$ is blue to all of $X$. No mixed monochromatic clique contains a vertex from all three blocks. [Bradač, Theorem 1.1](https://arxiv.org/html/2605.28793v3)

If $s\to\infty$ with $s=o(k)$, Bradač's Theorem 1.3 and the binomial upper bound give $\ln A,\ln B=(1+o(1))s\ln(k/s)$. Thus one of the $s$ successive differences of the actual sequence between $M_k$ and $M_{k+s}$ is at least $(A+B)/s$. Even $2A$ is $\exp(o(k))$ in this regime. The upper bound controls the uniform extension model. General growth across two prescribed indices and the limit of $R(k,k)^{1/k}$ remain open. [Bradač, Theorem 1.3](https://arxiv.org/html/2605.28793v3)
