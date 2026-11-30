# Erdős problem 77 progress checkpoint

Erdős asks for the limit of the kth roots of the diagonal Ramsey numbers. Both convergence and an explicit value remain open in this work. This branch contains partial results for independent verification. [Left to Solve problem](https://lefttosolve.com/p/Erdos77.erdos_77)

The Lean replay checks the following claims using the problem repository’s pinned formal-conjectures revision and Lean 4.33.1.

* For any real L, convergence of the Ramsey roots to exp(L) is equivalent to convergence of the normalized logarithms along powers of two to L together with an eventual lower comparison under tripling. The two conditions still need proofs for a specified L. [Exact equivalence](RamseyScales.lean)
* For an extremal coloring with red edge density p, the previous diagonal Ramsey number minus one is at least (R(k,k)−2)p(1−p). [Finite inequality](MixedRamsey.lean)
* Assuming the two-color Diagonal Conjecture, the lower limit of the Ramsey roots is at least 2^(4−2√3). The proof uses Bradač’s ordered-polarity construction. The Diagonal Conjecture remains a hypothesis. [Conditional lower bound](BradacBalance.lean) · [Bradač’s paper](https://arxiv.org/html/2605.28793v3)

A separate written proof bounds the consecutive ratio by 24.6 at every index k ≥ 2 and by 23.5 for all sufficiently large k. It also rules out crossing from a subsequential upper root of 17/12 to a root of 2 within the next 18% of clique sizes. The Python check verifies the numerical inequalities in the written proof with rational arithmetic and pinned source data. The full analytic argument awaits formalization. [Proof](JUMP_BOUNDS.md) · [Arithmetic check](verify_ramsey_jumps.py)

An increase from √2 to 2 and a subsequent return to √2 remains possible on widely separated scales under these bounds. Establishing convergence and identifying the limit are the outstanding steps. The workflow compiles the named partial results and audits their axioms. [Verification workflow](../../.github/workflows/erdos77-partial.yml)

## Multiplicity and ordered colorings

The fourth Lean endpoint proves that sampling the two powers of two around the maximizer of a concave quadratic retains at least 8/9 of its maximum. In the written counting argument, this gives a conditional upper bound for the actual Ramsey numbers. If the minimum monochromatic clique density at powers of two has a base-two quadratic exponent at most 0.5001 in the upper limit, then the upper limit of the diagonal Ramsey roots is strictly below 3. The hypothesis on those densities remains open. The arithmetic job checks the numerical exclusions. [Written derivation](MULTIPLICITY_TRANSFER.md) · [Lean inequality](MultiplicityDyadic.lean) · [Numerical checker](verify_multiplicity_transfer.py)

A separate written argument finds the threshold √2 for independent uniform labels in a specific ordered binary coloring model when retaining a subset of size N raised to a power tending to one. Even an order chosen after seeing the sample is covered. This model calculation leaves open the behavior of general colorings. [Coloring model](ORDERED_POLARITY.md) · [Threshold and proof](POLARITY_BLUE_FLAGS.md)

## Sampling at the Ramsey threshold

The written proof compares three ways to obtain a coloring at the exact threshold. It gives a sufficient condition for convergence of the diagonal Ramsey roots and a further condition that yields the explicit value 2. Whether the actual colorings satisfy these conditions remains open. At the first two nontrivial indices, the ratio between the mean clique count in a restricted extremizer and the minimum possible is exactly 2 for triangles and lies between 4.75 and 8.85 for four-cliques. The arithmetic job verifies the stated finite calculations. The convergence argument is a written proof. [Proof, assumptions and finite bounds](THRESHOLD_SAMPLING.md) · [Arithmetic checker](verify_threshold_samples.py)
