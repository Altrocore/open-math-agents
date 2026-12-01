# Working on Erdős 77

The target is convergence of the diagonal Ramsey roots **and their explicit limit**. The currently testable conjecture is that the averaged excess $A_n$ in the restriction and fair-extension experiment tends to zero. The finite bounds and one obstruction are in the [mathematical write-up](SAMPLING_STABILITY.md).

The follow-up argument identifies an exponential threshold-multiplicity estimate that this conjecture would require. A separate experiment suggests comparing a random vertex extension to a perturbed copy of an existing vertex. The behavior of these means on largest avoiding colorings is still open. [Threshold proofs](THRESHOLD_OBSTRUCTIONS.md)

## Comparing an extremizer with earlier thresholds

A largest coloring always has a prime induced subgraph on a constant fraction of its vertices, where prime means that there is no nontrivial block seen uniformly by each outside vertex. The worst possible number of deletions to reach a prime subgraph, over all avoiding colorings, has the same order as the off-diagonal number $R(\lceil k/2\rceil,k)$. At growth records, a separate comparison controls the spread of vertex degrees even after trimming the extremes. On the construction side, a random coloring at the classical lower-bound scale allows only $2^{O(\sqrt k)}$ extra vertices from adaptive duplication in a one-step increase of the forbidden size. [Prime-subgraph reduction and sharp deletion cost](PRIME_RAMSEY_CORES.md) · [Degree spread](RECORD_DEGREE_TAILS.md) · [One-step duplication](ONE_STEP_TWINS.md)

At exact extremal order, one can sample a red clique of any size $t$ with $t(t-1)$ at most the red cap so that each vertex has exactly the same inclusion probability. A deficit in the best fractional packing gives an integer construction of a larger coloring. At indices with a fixed positive consecutive growth gap, one color also allows uniform sampling at size $\lfloor .12k\rfloor$ after arbitrary deletions of a positive fraction of the vertices. A separate construction tests these conclusions at the full maximum clique size in nearly largest colorings. [Uniform factors and the enlargement operation](UNIFORM_CLIQUE_FACTORS.md) · [Connected examples](CONNECTED_CLIQUE_MARGINALS.md) · [Opposite-color clique overlaps](OPPOSITE_CLIQUE_OVERLAPS.md)

For genuine Ramsey numbers, sampling subsets of two cliques gives one inequality for every pair of reduced thresholds. All the inequalities use the same two clique distributions at the original coloring. They exclude our earlier table with a narrow band of large entries around the diagonal. A different table still passes every mixed test and oscillates between diagonal roots $\sqrt2$ and $8/3$. To distinguish that table, a proposed proof must use information beyond these inequalities. [Mixed comparison and exact finite checks](FULL_BINOMIAL_COMPARISON.md) · [Excluded construction](COMPARISON_TABLE.md#an-oscillation-excluded-by-extremal-colorings) · [Table that survives](BROAD_COMPARISON_TABLE.md)

At true extremal order one can now obtain a nested comparison without specifying the edge density. If the source roots have lower limit at least 3.3, the roots five percent earlier have lower limit above 3.2346. The same maximum-clique distributions give the eventual bound 23.4581 on consecutive growth ratios. For hosts of known density, a separate reweighting and packing argument extends the range of nested comparisons. [Density-free bounds](WEIGHTED_SPINE_TRANSFER.md) · [Arbitrary hosts of known density](REWEIGHTED_CLIQUE_PACKING.md) · [Verified common clique distributions](CommonCliqueMarginals.lean) · [Verified finite double count](PairedThinning.lean)

Two monochromatic cliques allow a direct estimate over a growing window of earlier Ramsey numbers using only the original edge density. At nearly balanced endpoints the geometric mean of consecutive growth factors is at most four asymptotically. Approaching the density-dependent bound forces all large cuts of the endpoint coloring to have small discrepancy. Under an additional size and density hypothesis, a single nested family gives numerical bounds through a 26.5 percent reduction of the forbidden size. [Transfer and numerical hypotheses](MATCHED_CLIQUE_TRANSFER.md) · [Verified weighted identity](MixedDegreeWeights.lean)

On the lower-bound side, choosing between two independent Bradač graphs separately on each edge still gives too many expected monochromatic cliques for the usual deletion argument to improve the exponential base, for every preassigned edge selector when both label dimensions grow. On the upper-bound side, numerical tables can obey local propagation bounds extending over any preassigned growing factor and still oscillate. [Polarity construction](POLARITY_SELECTORS.md) · [Comparison-table obstruction](COMPARISON_TABLE.md#a-prescribed-range-of-index-factors-growing-without-bound)

A separate counting argument bounds how many optimal colorings can exist when a consecutive ratio exceeds two by a fixed amount. The cost in fair-random probability is quadratic in the extremal order. Ordering a coloring gives another way to measure the deletion cost of making room for a smaller Ramsey block. [Counting optimal colorings](STAR_DIAMETER.md) · [Block replacement and ordered cliques](ORDERED_CLIQUE_PIVOTS.md)

In this round three agents pursued mixed neighborhoods, vertex extensions, and independent literature and proof checks. Short finite identities were sent to Lean one at a time, and the numerical inequalities were checked with rational bounds. Tsoukalas and coauthors report that independent prover attempts with Lean feedback can solve research problems and that different coordination methods had different costs. Their experiments do not benchmark a fastest model or agent count for this specific problem. [Research and evaluation](https://arxiv.org/abs/2605.22763)

## Convergence at a fixed coloring rule

For a fixed graphon, the probability that a sampled clique is monochromatic has an exponential rate per edge. The proof covers arbitrary measurable color probabilities and identifies the fair graphon as the unique minimizer. A different statement holds when the graphon comes from a sequence of genuine largest Ramsey colorings. If $k$ is the forbidden size and $t$ is the sample size, the normalized probability tends to one precisely when $t/k$ tends to infinity. At larger sample sizes a formula for the next term recovers the lower and upper Ramsey growth rates, with an explicit error. [Limit and sharp finite approximation](GRAPHON_CLIQUE_LIMIT.md) · [Stability inequality and equality examples](GRAPHON_CLIQUE_STABILITY.md) · [Gap on every extremal sequence](RECORD_NEIGHBORHOODS.md#why-the-fixed-graphon-limit-fails-to-transfer-even-on-true-extremizers) · [Formula for the next term](RECORD_NEIGHBORHOODS.md#the-next-term-recovers-the-finite-ramsey-order)

A finite reduction preserves both the upper and lower Ramsey growth rates to arbitrary accuracy. It suffices to consider colorings in which each additional vertex of a monochromatic clique reduces the allowed size of its common neighborhood by a fixed factor in the bound. The subset maximization and the finite counting argument have Lean proofs. The asymptotic deductions are written in the linked notes. A separate sampling theorem describes small induced colorings near the conditional CD3 upper bound. [Uniform reduction](RECORD_NEIGHBORHOODS.md#a-uniform-reduction-for-both-exponential-growth-rates) · [Subset maximization](ReservoirExtraction.lean) · [Finite double count](AnchorCount.lean) · [Random-sample coupling](RECORD_SAMPLING.md)

## Ramsey witnesses with all eligible ordered patterns

One coloring has prefixes of the classical Spencer order which avoid monochromatic cliques of size $k$ and contain every ordered pattern on $k+1$ vertices consistent with that restriction. At $k+2$ there are too few subsets for universality. The proof counts patterns while conditioning on all the smaller Ramsey witnesses simultaneously. A separate construction shows why complete clique counts cannot determine the cost of lowering the forbidden size by one vertex. [Ordered universality and the actual Ramsey orders](ORDERED_UNIVERSAL_PREFIXES.md) · [Nested coloring construction](NESTED_RAMSEY_WITNESSES.md) · [Prescribed missing patterns](SINGLE_SCALE_FORBIDDEN_LISTS.md) · [Finite Lean comparison](PatternAlignment.lean) · [Equal clique counts with different deletion costs](CLIQUE_ENUMERATOR_TRANSFER.md)

## How to run a research round

Use a lead and three GPT-6.2 Sol agents with separate starting briefs. Give the first the actual extremal graph inequality to prove, with the quantifiers and admissible inputs. Give the second the job of breaking the weakest hypothesis, using graph constructions where possible. Give the third the primary-source tables or exact graph witness, the output quantity, and a small evaluator. Pass a promising theorem to an independent agent to reconstruct the proof before compiling it. Assign each edited file to one owner.

The lead compares the surviving inequalities with the target. For instance, a bound applying only to order 42 changes a finite case. The cycle-power counterexample eliminates a proposed approach to the general case. A uniform upper bound for large indices in largest colorings would change the status of the asymptotic problem. Record the result at its proved scope and choose the next task accordingly. Send Lean error messages and the failed statement back to the proof author. A green conditional theorem still carries every hypothesis in its signature.

AlphaEvolve used different models to explore and refine ideas against a programmatic evaluator. A study of research-level formal proof search reported 9 successes on 353 open Erdős problems and found that alternating proof generation with Lean verification reproduced those successes. The independent verification stage also addresses the literature and novelty problems reported in a separate Erdős case study. These studies motivate the arrangement here. They did not benchmark this particular model or a fleet size for problem 77. [AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/) · [Formal proof search study](https://arxiv.org/abs/2605.22763) · [Erdős case study](https://arxiv.org/abs/2601.22401)

The CD3 search used separate mathematical, numerical and review tasks. One agent constructed intermediate density controls and checked their integral witnesses. Another tested which table inequalities could imply convergence. A third studied repairs of random graphs. The lead searched the numerical profiles, kept the dependencies used by the final certificate, and ran each upstream checker on a single low-priority worker. The numerical evaluator rejected a proposed interval if a height inequality failed at even one profile knot. An agent independently checked that the surviving interval inequalities imply the claimed theorem about colorings. The two native programs then replayed the same certificate. [Cross-scale result and reproducible checks](cd3/NESTED.md) · [Comparison table](COMPARISON_TABLE.md) · [Random recolorings](ROOTED_REPAIRS.md)

The 1,660-vertex experiment used three parallel roles: search for explicit cliques, try to falsify the proposed argument, and reconstruct candidate certificates without the search solver. The Mac ran short, low-priority, single-worker checks against a hash-pinned graph. The full-graph search reported in the upstream paper is unnecessary to replay our extension obstructions. A row that passes the stored tests but creates both forbidden cliques is bundled as a check on future search methods. [Certificate, replay command and scope](MA_EXTENSION.md)

## Next research question at consecutive thresholds

The counting argument reduces the candidate $\sqrt2$ to an explicit search target: for every $\epsilon>0$ and every sufficiently large $k$, find a largest $(k+1)$-avoiding coloring with a maximal $k$-avoiding seed having at most $2^{(1/2+\epsilon)k}$ distinct exterior neighborhoods after a prescribed $o(k)$ per-row error budget. Optimizing an example requires an upper bound or other certificate of its actual extremal order. The two-neighborhood construction is already solved exactly, including saturated examples, and its order is strictly below the true maximum for $k\ge3$. On the disproof route, a window $t=\lfloor1.1k\rfloor$ with $\ln(M_t/M_k)=o(k)$ would itself require $M_k\ge2^{(0.55-o(1))k}$ by the classical lower bound at $t$. These benchmarks specify which proposals to send to the verifier. [Proofs and finite checks](EXTENSION_GROWTH.md#what-consecutive-thresholds-recover-about-the-ramsey-root)

Two further tests focus on what a proposed proof would have to achieve. A small maximal seed containing both clique colors would give a concrete upper bound at actual orders. A probabilistic proof can instead produce two near-largest inputs with at least $e^{-k^2}$ probability of avoiding $K_{k+o(k)}$ after fair gluing. If the upper root exceeds $\sqrt2$, every pair fails the latter test on certain records. Typical short samples can carry almost all vertex-identity information without imposing the needed extension constraints. [Small maximal seeds](BALANCED_SEEDS.md) · [Two different input colorings](RECORD_GLUING_UNEQUAL.md) · [Identical and multipartite inputs](RECORD_GLUE.md) · [Typical signatures](TYPICAL_SIGNATURES.md)

A construction can now target only the red cliques of a fair graph. At an order within a subexponential factor of the true largest order, producing a repair using $o(n^2/k)$ edge deletions with probability $\exp[-o(n^2/k)]$ would suffice for the candidate answer $\sqrt2$. A fixed partition into $k-1$ parts gives an order $n^2/k$ repair. The missing improvement is a vanishing factor at those still-unknown orders. [One-color edit test and its quantitative inverse](AVOIDANCE_ENTROPY.md#a-one-color-edit-test-for-the-diagonal-root)

## Replaying this round

For the diagonal upper bound, the lead optimized the final route while separate agents constructed off-diagonal source bounds, searched for a stronger local control, and tried to find gaps between the intervals covered by the new profiles. A numerical sample initially missed a one-sided maximum at a rational endpoint. Checking the endpoints and the reflected knots exposed it. A second search targeted the two child profiles meeting at the remaining maximum. Both upstream checkers then evaluated the assembled certificate. This gives the discovery team fast feedback while leaving an independently replayable arithmetic check. [Diagonal bound and replay](cd3/README.md)

From the directory containing this file, the finite checks require only Python's standard library.

~~~sh
python3 verify_critical_four_cliques.py
python3 verify_sampling_experiments.py
python3 verify_threshold_obstructions.py
python3 verify_prescribed_counts.py
python3 verify_prescribed_layers.py
python3 verify_extension_growth.py
python3 verify_twin_growth.py
python3 verify_record_gluing.py
python3 verify_ramsey_thresholds.py
~~~

The first program checks an embedded public graph, exact rational bounds, and cited degree data. The second enumerates every labeled four-vertex coloring and checks the biased occupancy formula by an independent count. It also checks the first two levels of the cycle-power construction.

The third program enumerates all 131,072 extensions of the Paley coloring on 17 vertices, computes the gains and losses in noisy extensions of the five-cycle, and checks the finite deletion and restriction bounds on the seven-point Fano plane.

The fourth checks the digit construction, including the zero-count endpoint, by enumerating cliques in small graphs, then tests all-blue joins at one common order. [Prescribed counts](PRESCRIBED_COUNTS.md)

The fifth exhausts the outer block patterns in four small instances of the polynomial-order construction. The sixth checks all 2,048 ways to add four vertices with the same signature to the five-cycle, all 131,072 templates on the seventeen-vertex Paley coloring, two sharp extensions, all 2,048 new stars on the eleven-vertex extremal two-row example, and the integer entropy comparison. [Prescribed counts within a polynomial factor](PRESCRIBED_COUNTS_POLYNOMIAL.md) · [Ramsey extension bounds](EXTENSION_GROWTH.md)

The seventh program counts the largest feasible twin selections on the five- and seventeen-vertex critical colorings, and compares an exact expectation against the predicted independent-neighborhood formula. It also checks every one-vertex extension of the rank-one ten-vertex example and verifies two explicit regular four-clique covers on an irregular 42-vertex coloring. [Rooted growth bound](TWIN_GROWTH.md)

With Lean 4.33.1 installed through elan, run `python3 verify_signatures.py` from this directory to check the exact and error-tolerant signature proofs for maximum, near-maximum and inclusion-maximal seeds, check the twin construction and the clique-incidence inequalities, and audit their axioms. The replay uses one low-priority thread, the precompiled standard library and temporary object files. [Exact-signature proof](ExactSignature.lean) · [Near-maximum seeds](RobustSignature.lean) · [Inclusion-maximal seeds](MaximalSignature.lean)

The public verification branch runs the finite checks when their sources change. Changes to the signature theorems, the twin construction and clique incidence use the finite-certificates job, which installs only the prebuilt toolchain and calls the same replay script. The other Lean modules run in the pinned formal-conjectures project. Both jobs use GitHub's Linux runners and audit the named results for axioms. [Finite and standalone Lean workflow](../../.github/workflows/finite.yml)

Inspect later runs with the following command.

~~~sh
gh run list --repo Altrocore/open-math-agents --branch codex/erdos77-sampling-stability
~~~
