# Erdős 77 research and verification

The diagonal Ramsey limit and its value remain open. This branch records a conditional route to the value two, an unconditional lower bound of 1,736 monochromatic four-cliques in every 42-vertex coloring avoiding a monochromatic five-clique, and an obstruction to using vertex saturation alone. [Results and hypotheses](research/erdos77/SAMPLING_STABILITY.md)

At the true Ramsey threshold, adding a vertex and restricting a larger coloring give distributions whose total variation distance tends to one. The proof counts how many vertices must be removed to destroy all monochromatic cliques. A second experiment with a perturbed copy of a vertex recovers the exponential growth rate from a ratio of expected counts. [Proofs and remaining estimates](research/erdos77/THRESHOLD_OBSTRUCTIONS.md)

A Ramsey coloring that contains a nearly largest smaller coloring admits only a bounded number of outside vertices with similar neighborhoods in it. The bound is sharp for exact copies of a neighborhood. At a set of indices of lower density greater than 1/400, every largest coloring at a ten-percent increase in clique size has exponentially many different neighborhoods across every inclusion-maximal smaller seed. These survive a linear number of errors per vertex. A seed close to the maximum possible order tolerates exponentially many errors. [Extension theorem, packing and rank bounds](research/erdos77/EXTENSION_GROWTH.md)

A second construction realizes every prescribed number of monochromatic cliques through $k^{Dk}$, for fixed $D>0$, at one order within a polynomial factor of the true Ramsey threshold. [Polynomial-order construction](research/erdos77/PRESCRIBED_COUNTS_POLYNOMIAL.md)

The finite evaluator runs exact arithmetic with an embedded 42-vertex witness. A separate enumerator checks the bias formula on all labeled four-vertex colorings. The Lean job compiles the named analytic and finite lemmas on the pinned formal-conjectures revision and audits their axioms. [Research workflow and reproduction commands](research/erdos77/RESEARCH_WORKFLOW.md) · [Lean job](.github/workflows/stability.yml) · [Finite job](.github/workflows/finite.yml)
