# Erdős 77 research and verification

The diagonal Ramsey limit and its value remain open. This branch records a conditional route to the value two, an unconditional lower bound of 1,736 monochromatic four-cliques in every 42-vertex coloring avoiding a monochromatic five-clique, and an obstruction to using vertex saturation alone. [Results and hypotheses](research/erdos77/SAMPLING_STABILITY.md)

At the true Ramsey threshold, adding a vertex and restricting a larger coloring give distributions whose total variation distance tends to one. The proof counts how many vertices must be removed to destroy all monochromatic cliques. A second experiment with a perturbed copy of a vertex recovers the exponential growth rate from a ratio of expected counts. [Proofs and remaining estimates](research/erdos77/THRESHOLD_OBSTRUCTIONS.md)

A construction on a single vertex set realizes a prescribed number of monochromatic cliques by encoding digits. Its order has the same asymptotic root as the actual Ramsey numbers. [Construction and bounds](research/erdos77/PRESCRIBED_COUNTS.md)

The finite evaluator runs exact arithmetic with an embedded 42-vertex witness. A separate enumerator checks the bias formula on all labeled four-vertex colorings. The Lean job compiles the named analytic and finite lemmas on the pinned formal-conjectures revision and audits their axioms. [Research workflow and reproduction commands](research/erdos77/RESEARCH_WORKFLOW.md) · [Lean job](.github/workflows/stability.yml) · [Finite job](.github/workflows/finite.yml)
