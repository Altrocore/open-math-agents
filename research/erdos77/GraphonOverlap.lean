import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace Erdos77

/-- Entrywise nonnegativity allows an overlap row sum to be bounded by
the corresponding quota row sum. The resulting quadratic bound scales
with the total overlap, rather than the total quota. -/
theorem overlap_quadratic_le_of_row_bounds
    {I : Type*} (indices : Finset I) (matrix : I → I → ℝ) (overlap quota : I → ℝ)
    (bound : ℝ) (hmat : ∀ i j, 0 ≤ matrix i j)
    (hoverlap : ∀ i, 0 ≤ overlap i) (hle : ∀ i, overlap i ≤ quota i)
    (hrow : ∀ i ∈ indices, (∑ j ∈ indices, matrix i j * quota j) ≤ bound) :
    (∑ i ∈ indices, overlap i * (∑ j ∈ indices, matrix i j * overlap j)) ≤
      (∑ i ∈ indices, overlap i) * bound := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hoverlap i)
  exact (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hmat i j))).trans
    (hrow i hi)

/-- Rounding each quota at most one above the scaled weights costs at
most a uniform bound on the matrix row sums. -/
theorem overlap_quadratic_le_of_rounded_quotas
    {I : Type*} (indices : Finset I) (matrix : I → I → ℝ) (overlap quota weight : I → ℝ)
    (scale cost rowError : ℝ) (hmat : ∀ i j, 0 ≤ matrix i j)
    (hoverlap : ∀ i, 0 ≤ overlap i) (hle : ∀ i, overlap i ≤ quota i)
    (hround : ∀ i, quota i ≤ scale * weight i + 1)
    (hcost : ∀ i ∈ indices, (∑ j ∈ indices, matrix i j * weight j) = cost)
    (herror : ∀ i ∈ indices, (∑ j ∈ indices, matrix i j) ≤ rowError) :
    (∑ i ∈ indices, overlap i * (∑ j ∈ indices, matrix i j * overlap j)) ≤
      (∑ i ∈ indices, overlap i) * (scale * cost + rowError) := by
  apply overlap_quadratic_le_of_row_bounds indices matrix overlap quota _ hmat hoverlap hle
  intro i hi
  calc
    (∑ j ∈ indices, matrix i j * quota j) ≤
        ∑ j ∈ indices, matrix i j * (scale * weight j + 1) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hround j) (hmat i j))
    _ = scale * (∑ j ∈ indices, matrix i j * weight j) +
        ∑ j ∈ indices, matrix i j := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg (fun z => z + ∑ j ∈ indices, matrix i j)
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm (matrix i j) scale, mul_assoc]
    _ ≤ scale * cost + rowError := by
      rw [hcost i hi]
      exact add_le_add le_rfl (herror i hi)

/-- Uniformly choosing a successful subpool costs at most a factor two
in the inclusion bound for prescribed vertices of the chosen subset. -/
theorem conditional_subpool_inclusion_le
    {Ω V : Type*} [DecidableEq V] (population successful : Finset Ω)
    (pool chosen : Ω → Finset V) (prescribed : Finset V) (ratio : ℝ)
    (hpos : 0 < successful.card)
    (hhalf : (population.card : ℝ) ≤ 2 * successful.card)
    (hsubset : successful ⊆ population)
    (hchosen : ∀ a ∈ successful, chosen a ⊆ pool a)
    (hpool : ((population.filter (fun a => prescribed ⊆ pool a)).card : ℝ) ≤
      population.card * ratio ^ prescribed.card) :
    ((successful.filter (fun a => prescribed ⊆ chosen a)).card : ℝ) / successful.card ≤
      2 * ratio ^ prescribed.card := by
  have hcard : ((successful.filter (fun a => prescribed ⊆ chosen a)).card : ℝ) ≤
      (population.filter (fun a => prescribed ⊆ pool a)).card := by
    exact_mod_cast Finset.card_le_card (fun a ha => by
      obtain ⟨hgood, hcover⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hsubset hgood, hcover.trans (hchosen a hgood)⟩)
  have hpositive : 0 < (successful.card : ℝ) := by exact_mod_cast hpos
  have hpop : 0 < (population.card : ℝ) := by
    exact_mod_cast hpos.trans_le (Finset.card_le_card hsubset)
  have hpow : 0 ≤ ratio ^ prescribed.card := by
    by_contra h
    exact (not_lt_of_ge ((Nat.cast_nonneg _).trans hpool))
      (mul_neg_of_pos_of_neg hpop (lt_of_not_ge h))
  apply (div_le_iff₀ hpositive).2
  calc
    _ ≤ population.card * ratio ^ prescribed.card := hcard.trans hpool
    _ ≤ (2 * successful.card) * ratio ^ prescribed.card :=
      mul_le_mul_of_nonneg_right hhalf hpow
    _ = _ := by rw [mul_assoc, mul_comm (successful.card : ℝ), ← mul_assoc]

#print axioms overlap_quadratic_le_of_row_bounds
#print axioms overlap_quadratic_le_of_rounded_quotas
#print axioms conditional_subpool_inclusion_le

end Erdos77
