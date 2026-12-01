import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar moment comparison and the matrix trace-power bound. The trace bound
uses the Frobenius norm and does not require symmetry or diagonalization. -/

namespace Erdos77.CliqueMoment

open scoped BigOperators

/-- For a finite family of nonnegative real numbers, the squared sum of
the `v`th powers is bounded by the `v`th power of the sum of squares.
The integer exponent may be odd or even. -/
theorem sum_pow_sq_le_sum_sq_pow {I : Type*} (s : Finset I) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {v : ℕ} (hv : 2 ≤ v) :
    (∑ i ∈ s, a i ^ v) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) ^ v := by
  let total := ∑ i ∈ s, a i ^ 2
  have hEach : ∀ i ∈ s, a i ^ 2 ≤ total := by
    intro i hi
    exact Finset.single_le_sum (f := fun j => a j ^ 2)
      (fun j _ => sq_nonneg (a j)) hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  change (∑ i ∈ s, a i ^ (2 + d)) ^ 2 ≤ total ^ (2 + d)
  have hPair : ∀ i ∈ s, ∀ j ∈ s, a i ^ (2 + d) * a j ^ (2 + d) ≤
      (a i ^ 2 * a j ^ 2) * total ^ d := by
    intro i hi j hj
    have hProduct : a i * a j ≤ total := by
      nlinarith [hEach i hi, hEach j hj, sq_nonneg (a i - a j)]
    have hPower : (a i * a j) ^ d ≤ total ^ d :=
      pow_le_pow_left₀ (mul_nonneg (ha i hi) (ha j hj)) hProduct d
    calc
      a i ^ (2 + d) * a j ^ (2 + d) =
          (a i ^ 2 * a j ^ 2) * (a i * a j) ^ d := by
        rw [pow_add, pow_add, mul_pow]
        ring
      _ ≤ (a i ^ 2 * a j ^ 2) * total ^ d :=
        mul_le_mul_of_nonneg_left hPower (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc
    (∑ i ∈ s, a i ^ (2 + d)) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, a i ^ (2 + d) * a j ^ (2 + d) := by
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (a i ^ 2 * a j ^ 2) * total ^ d :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hPair i hi j hj
    _ = total ^ (2 + d) := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      change total * total * total ^ d = total ^ (2 + d)
      rw [pow_add, pow_two]

/-- The signed version for real eigenvalues, including odd powers. -/
theorem sum_signed_pow_sq_le_sum_sq_pow {I : Type*} (s : Finset I) (a : I → ℝ)
    {v : ℕ} (hv : 2 ≤ v) :
    (∑ i ∈ s, a i ^ v) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) ^ v := by
  have hAbs : |∑ i ∈ s, a i ^ v| ≤ ∑ i ∈ s, |a i| ^ v := by
    simpa only [abs_pow] using Finset.abs_sum_le_sum_abs (fun i => a i ^ v) s
  have hSquare := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs] at hSquare
  refine hSquare.trans ?_
  simpa only [sq_abs] using sum_pow_sq_le_sum_sq_pow s (fun i => |a i|)
    (fun i _ => abs_nonneg (a i)) hv

open scoped Matrix.Norms.Frobenius

private theorem frobenius_sq {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem trace_mul_sq_le_frobenius {I : Type*} [Fintype I]
    (A B : Matrix I I ℝ) : (Matrix.trace (A * B)) ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
    (fun ij => A ij.1 ij.2) (fun ij => B ij.2 ij.1)
  rw [← Finset.univ_product_univ] at hCS
  simp only [Finset.sum_product] at hCS
  have hSwap : (∑ i, ∑ j, B j i ^ 2) = ∑ i, ∑ j, B i j ^ 2 := Finset.sum_comm
  rw [hSwap, ← frobenius_sq A, ← frobenius_sq B] at hCS
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using hCS

/-- The squared trace of a positive power, bounded by entrywise squares.
The result holds for arbitrary real square matrices and all exponents at least two. -/
theorem trace_pow_sq_le_sum_sq_pow {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) {v : ℕ} (hv : 2 ≤ v) :
    (Matrix.trace (A ^ v)) ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) ^ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hv
  have hPower : ‖A ^ (1 + d)‖ ≤ ‖A‖ ^ (1 + d) :=
    norm_pow_le' A (Nat.add_pos_left Nat.one_pos d)
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hPower 2
  have hExponent : 2 + d = (1 + d) + 1 := by omega
  have hFactor : A ^ (2 + d) = A ^ (1 + d) * A := by rw [hExponent, pow_succ]
  calc
    (Matrix.trace (A ^ (2 + d))) ^ 2 = (Matrix.trace (A ^ (1 + d) * A)) ^ 2 := by
      rw [hFactor]
    _ ≤ ‖A ^ (1 + d)‖ ^ 2 * ‖A‖ ^ 2 := trace_mul_sq_le_frobenius _ _
    _ ≤ (‖A‖ ^ (1 + d)) ^ 2 * ‖A‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
    _ = (∑ i, ∑ j, A i j ^ 2) ^ (2 + d) := by
      rw [← frobenius_sq, pow_right_comm ‖A‖ (1 + d) 2, ← pow_succ, ← hExponent]

#print axioms sum_pow_sq_le_sum_sq_pow
#print axioms sum_signed_pow_sq_le_sum_sq_pow
#print axioms trace_pow_sq_le_sum_sq_pow

end Erdos77.CliqueMoment
