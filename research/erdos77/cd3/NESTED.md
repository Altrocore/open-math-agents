# How a low diagonal Ramsey number constrains larger ones

Write $R(k)=R(k,k)$ and $r_k=R(k)^{1/k}$. The conclusions below use the finite bank theorem in Canli's CD3 preprint. The certificate includes a diagonal bound and a bound on how rapidly $r_k$ can recover from a subsequence tending to $\sqrt2$. [Underlying bank theorem](https://github.com/arhancanli/quantavane-diagonal-ramsey/blob/1ea3344a24d995520927784329e0706eb1514bf9/papers/diagonal-ramsey-2026/unconditional/P3_BANKS.md#p33-theorem-57-bank-validity)

For every sequence $k_i\to\infty$ with $r_{k_i}\to\sqrt2$, each row satisfies
$$
\limsup_i\ \max_{k_i\le h\le m k_i}r_h\le e^a.
$$

| $m$ | Host exponent $a$ | Upper base $e^a$ (rounded up) | Extracted base $b$ |
|---:|---:|---:|---:|
| 5 | 1.2438 | 3.46876978 | 1.4151 |
| 9 | 1.24615 | 3.47693098 | 1.41445 |
| 16 | 1.2468 | 3.47919172 | 1.41430 |
| 40 | 1.2471 | 3.48023563 | 1.41427 |
| 100 | 1.24719 | 3.48054887 | 1.41423 |
| 200 | 1.247205 | 3.48060107 | 1.41422 |
| 300 | 1.247215 | 3.48063588 | 1.414217 |
| 365 | 1.24721611 | 3.48063974 | 1.4142136 |
| 1000 | 1.24721613 | 3.48063981 | 1.4142136 |

The 365-fold row replaces the first interval of the 300-fold schedule. [Additional interval proof and replay](WINDOW365.md)

The 1000-fold row uses 30 further direct profiles. Its schedule has 114 cells and 536 rational height comparisons. The host exponent is $0.000000004592$ below the combined diagonal exponent. The bound applies after any sequence of low roots satisfying the hypothesis above. Whether such a sequence exists remains open. Run the combined replay with `--window1000` to check the native profiles and the integral over the entire range. Both upstream checkers accepted the same native delta, SHA-256 `3d946592694c0a54831012b99be4e611a09859204c67de2bb6b238bf26670e88`, with 63,678 auxiliary cells. [Complete schedule](window1000.json) · [Native and rational replay](improved_diagonal.py) · [Public checker logs](https://github.com/Altrocore/open-math-agents/actions/runs/46745314853/job/142993292157)

In each row, any sufficiently large coloring on $n\ge e^{ah}$ vertices avoiding a monochromatic $K_h$ has a single ordering whose first $\lfloor b^t\rfloor$ vertices avoid a monochromatic $K_t$ for **every** integer $h/m\le t\le h$. The table gives $m,a,b$. Apply this assertion at $t=k_i$ to a coloring on $R(h)-1$ vertices. If its order reaches $e^{ah}$ at infinitely many eligible $h$, then $r_{k_i}\ge b-o(1)$ on that subsequence. All the specified values of $b$ strictly exceed $\sqrt2$. This proves the displayed uniform bound, including when the index attaining the maximum varies with $i$. The same proof applies to any subsequence for which $\limsup_i r_{k_i}<b$.

If the low subsequence also satisfies $k_{i+1}\le300k_i$ eventually, those intervals cover all sufficiently large integers. The 300-fold row then gives the global bound $\limsup_k r_k\le e^{1.247215}<3.48063588$. With $k_{i+1}\le5k_i$ eventually the fivefold row gives $\limsup_k r_k<3.46876978$. Whether such a subsequence exists is open.

The refined certificate gives $R(h)\le\lceil C e^{Zh}\rceil$ for a constant $C\ge1$, where $Z=1.247216202842$ and $e^Z<3.480640063$. The original nested certificate gave $Z=1.247217191407$ and $e^Z<3.480643504$. This comparison uses the denser color at the diagonal. All rows have $a<Z$ for this earlier certificate. The subsequent unconditional exponent $1.247216134592$ improves on the host exponent in the original 365-fold row. Two adjusted breakpoints recover the displayed 365-fold row at $a=1.24721611$. All nine displayed rows now improve on the combined diagonal exponent under their low-subsequence hypothesis. [Combined diagonal certificate](README.md) The existence of a subsequence with $r_{k_i}\to\sqrt2$, the convergence of $r_k$, and its exact limit remain open. [Earlier numerical bound and input provenance](README.md)

## Controlling the number of cliques

Fix one color. After selecting a clique of $j$ vertices in that color, any subset of its common neighborhood avoids a clique of size $h-j$ in that color and a clique of size $h$ in the opposite color. For each table row the data give a step function $q$ on $0\le x\le1$. Set
$$
Y(x)=a+\int_0^x\log q(u)\,du.
$$
There are constants $C_1$ and $\delta>0$ such that whenever $x=j/h$ and a subset in this neighborhood has at least $C_1e^{h(Y(x)-\delta)}$ vertices, its density in the chosen color is below $q(x)$. We explain the certificate for this assertion below.

Put $N_0=n$ and $N_{j+1}=q(j/h)N_j$. The finite number of jumps gives $\log N_{j+1}\ge hY(j/h)-O(1)$ uniformly for $j<h$. In a candidate set of size at most $N_j$, repeatedly remove a vertex of minimum degree in the chosen color. Charge each clique to its first removed vertex. While the remaining set has more than $N_{j+1}$ vertices, its density is below $q(j/h)$, so the removed vertex has fewer than $N_{j+1}$ forward neighbors. When at most $N_{j+1}$ vertices remain, the same size bound is automatic. Each child set is therefore a subset of the new common neighborhood with at most $N_{j+1}$ vertices. Iteration bounds the number of cliques of size $t$ in this color by
$$
n^t\prod_{i=0}^{t-2}q(i/h)^{t-1-i}.
$$

For $\lambda=t/h$, the negative logarithm of the product divided by $h^2$ differs by $O(1/h)$ from $I(\lambda)=\int_0^\lambda(\lambda-u)(-\log q(u))\,du$, uniformly in $t$. This follows by summation separately between the finitely many breakpoints. Every row verifies $I(\lambda)>\lambda^2\log b$ throughout $[1/m,1]$. Continuity on this compact interval supplies a strictly positive minimum gap. In a uniform random ordering a specified $t$-set occurs among the first $\lfloor b^t\rfloor$ positions with probability at most $(b^t/n)^t$. The expected number of forbidden cliques across both colors and all eligible $t$ is at most $2h\exp[-\Omega(h^2)]$. Some ordering therefore meets every threshold at once.

## Checking each density interval

A profile with threshold $p\le q$ and exponent $L(r)$ covers colorings of density at least $q$, with forbidden sizes in ratio $r=h/(h-j)$. Where $r$ belongs to the profile domain, the normalized upper exponent is $(1-x)L(1/(1-x))$. On a linear profile cell $L(r)=u+vr$ this equals $u(1-x)+v$. A global source pair $(A,B)$ gives $A(1-x)+B$ without a density condition. The certificate compares each exponent with $Y(x)-10^{-10}$ at the two ends and every transformed profile knot inside the interval.

A rational endpoint $r_0$ of a profile can also cover ratios outside its domain. A clique of either enlarged forbidden size contains a clique of the corresponding original size. Choose enlarged sizes in ratio $r_0$ as the smallest common integer multiple of its numerator and denominator that dominates the requested pair coordinatewise. The larger scale costs at most $O(1)$ in the logarithmic bound, uniformly in $h,j$ for this fixed endpoint. The resulting normalized exponent is $L(r_0)\max\{1-x,1/r_0\}$. All profiles and endpoints in the certificate are finite in number, so a single constant absorbs these integer roundings, the bank's constants and its ceilings. The same reasoning works for either choice of the target color.

The original nested extension contains 22 extra controls, 507 extra direct profiles and a replacement diagonal route with 266 cells. The refinement adds 28 direct profiles at active switches and uses a 301-cell diagonal route. It uses the same terminal control and source and keeps the original density schedules. [Append-only refinement](refined.json) Near density one half, the additional controls give smaller steps in the tradeoff between the required density and the size of the common neighborhood. A direct profile can serve both as a child in the global diagonal route and as a bound on a neighborhood during the extraction.

The density thresholds may rise temporarily when one profile ends. The exact check integrates lower enclosures on $-\log q$ and subtracts an upper enclosure on $\lambda^2\log b$. On each cell this is a quadratic. Checking its endpoints and any interior minimum proves strict positivity throughout the required interval. The logarithm enclosures use the rational odd-power series in $(v-1)/(v+1)$ and a geometric tail bound. The direction of every rounding is explicit. [Exact schedule and native replay](verify_nested.py) · [Certificate extension](nested.json)

## Replay

The extension reuses the pinned stock CD3 bank and the earlier local certificate. The original checker validates every new control and direct profile and the new complementary diagonal root. The Python replay then checks the density schedule and the integral inequalities as exact rational comparisons. The combinatorial transfer above is an ordinary mathematical proof. The CD3 analytic theorem has not been formalized end to end in Lean and its author describes it as awaiting external peer review. [Pinned inputs and environment setup](README.md#replaying-the-checks)

Both stock checkers accepted the same native delta for the original nested extension, SHA-256 `e4827e5a6cceb0b6dc321abecb826dc04196a45b194920aca82bd754eb0751ad`. The local rational replay took 352.7 seconds and the Arb replay took 56.7 seconds. Each used one worker and under 225 MiB peak resident memory. The seven density schedules span 470 intervals and require 2,886 rational height comparisons in addition to the quadratic checks.

~~~sh
python3 -I verify_nested.py A quant zbs.json
.replay/bin/python -I verify_nested.py B quant zbs.json
~~~

The default replay uses the refined root. Pass `--original` to replay the original nested root and profiles. Both native programs accepted the refined root with 301 route cells and 52,868 auxiliary cells. They agreed byte for byte on the native delta with SHA-256 `bae5528d1c4822ee60ea4f5637967f703018211bcc7bef559dbd85741b7dddba`. [Remote rational and interval checker log](https://github.com/Altrocore/open-math-agents/actions/runs/46688043834)

The Lean endpoint states the decimal exponential comparisons for both certificates and checks the deduction of the limsup from the finite Ramsey bound, and the deduction of uniform subsequence bounds from a general cross-scale implication. The finite bank bound and the combinatorial extraction remain mathematical inputs to those deductions. [Lean endpoint](Endpoint.lean)
