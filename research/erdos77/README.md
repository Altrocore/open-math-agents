# Erdős problem 77 progress checkpoint

Erdős asks for the limit of the kth roots of the diagonal Ramsey numbers. Both convergence and an explicit value remain open in this work. This branch contains partial results for independent verification. [Left to Solve problem](https://lefttosolve.com/p/Erdos77.erdos_77)

The Lean replay checks three claims using the problem repository’s pinned formal-conjectures revision and Lean 4.33.1.

* For any real L, convergence of the Ramsey roots to exp(L) is equivalent to convergence of the normalized logarithms along powers of two to L together with an eventual lower comparison under tripling. The two conditions still need proofs for a specified L. [Exact equivalence](RamseyScales.lean)
* For an extremal coloring with red edge density p, the previous diagonal Ramsey number minus one is at least (R(k,k)−2)p(1−p). [Finite inequality](MixedRamsey.lean)
* Assuming the two-color Diagonal Conjecture, the lower limit of the Ramsey roots is at least 2^(4−2√3). The proof uses Bradač’s ordered-polarity construction. The Diagonal Conjecture remains a hypothesis. [Conditional lower bound](BradacBalance.lean) · [Bradač’s paper](https://arxiv.org/html/2605.28793v3)

A separate written proof bounds the consecutive ratio by 24.6 at every index k ≥ 2 and by 23.5 for all sufficiently large k. It also rules out crossing from a subsequential upper root of 17/12 to a root of 2 within the next 18% of clique sizes. The Python check verifies the numerical inequalities in the written proof with rational arithmetic and pinned source data. The full analytic argument awaits formalization. [Proof](JUMP_BOUNDS.md) · [Arithmetic check](verify_ramsey_jumps.py)

An increase from √2 to 2 and a subsequent return to √2 remains possible on widely separated scales under these bounds. Establishing convergence and identifying the limit are the outstanding steps. The workflow compiles the named partial results and audits their axioms. [Verification workflow](../../.github/workflows/erdos77-partial.yml)
