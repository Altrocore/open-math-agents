import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Algebra for the uniform-witness overlap estimate. The forest count and
probabilistic tail argument are separate from this certificate. -/

namespace Erdos77.EdgeNoiseTail

open scoped BigOperators

/-- Here `a` is the log pool order and `overhead` bounds the log cost
per endpoint of specifying and sampling an overlap. -/
noncomputable def logOverlap (a overhead xi t : ℝ) : ℝ :=
  (-a + overhead) * t + xi * t * (t - 1) / 2

theorem logOverlap_le_of_cutoff {a overhead xi t cutoff saving : ℝ}
    (hXi : 0 ≤ xi) (hT : 0 ≤ t) (hCutoff : t ≤ cutoff)
    (hSaving : overhead + xi * cutoff / 2 + saving ≤ a) :
    logOverlap a overhead xi t ≤ -saving * t := by
  have hProduct : xi * (t - 1) ≤ xi * cutoff :=
    mul_le_mul_of_nonneg_left (by linarith) hXi
  have hCoefficient : -a + overhead + xi * (t - 1) / 2 ≤ -saving := by
    linarith
  unfold logOverlap
  nlinarith [mul_le_mul_of_nonneg_right hCoefficient hT]

/-- The bounded-overlap estimate and the full-range estimate combine to give
the same loss of two endpoint factors throughout the overlap sum. -/
theorem exp_logOverlap_two_ranges {a overhead xi t r cutoff saving largeSaving : ℝ}
    (hXi : 0 ≤ xi) (hT : 2 ≤ t) (hR : t ≤ r)
    (hSaving : 0 ≤ saving) (hLargeSaving : 0 ≤ largeSaving)
    (hSmall : overhead + xi * cutoff / 2 + saving ≤ a)
    (hLarge : overhead + xi * r / 2 + largeSaving ≤ a)
    (hSplit : 2 * saving ≤ largeSaving * cutoff) :
    Real.exp (logOverlap a overhead xi t) ≤ Real.exp (-2 * saving) := by
  apply Real.exp_le_exp.mpr
  by_cases hCutoff : t ≤ cutoff
  · have hOverlap := logOverlap_le_of_cutoff hXi (by linarith) hCutoff hSmall
    nlinarith [mul_le_mul_of_nonneg_left hT hSaving]
  · have hOverlap := logOverlap_le_of_cutoff hXi (by linarith) hR hLarge
    have hGrow := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hCutoff)) hLargeSaving
    linarith

theorem sum_exp_logOverlap_two_ranges {I : Type*} (cases : Finset I) (t : I → ℝ)
    {a overhead xi r cutoff saving largeSaving : ℝ}
    (hXi : 0 ≤ xi) (hT : ∀ i ∈ cases, 2 ≤ t i ∧ t i ≤ r)
    (hSaving : 0 ≤ saving) (hLargeSaving : 0 ≤ largeSaving)
    (hSmall : overhead + xi * cutoff / 2 + saving ≤ a)
    (hLarge : overhead + xi * r / 2 + largeSaving ≤ a)
    (hSplit : 2 * saving ≤ largeSaving * cutoff) :
    (∑ i ∈ cases, Real.exp (logOverlap a overhead xi (t i))) ≤
      (cases.card : ℝ) * Real.exp (-2 * saving) := by
  calc
    (∑ i ∈ cases, Real.exp (logOverlap a overhead xi (t i))) ≤
        ∑ _i ∈ cases, Real.exp (-2 * saving) := by
      exact Finset.sum_le_sum fun i hi =>
        exp_logOverlap_two_ranges hXi (hT i hi).1 (hT i hi).2 hSaving
          hLargeSaving hSmall hLarge hSplit
    _ = (cases.card : ℝ) * Real.exp (-2 * saving) := by simp

#print axioms logOverlap_le_of_cutoff
#print axioms exp_logOverlap_two_ranges
#print axioms sum_exp_logOverlap_two_ranges

end Erdos77.EdgeNoiseTail
