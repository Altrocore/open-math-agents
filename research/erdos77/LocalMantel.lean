import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-! Summing component Mantel bounds and counting ordered near pairs. -/

namespace Erdos77.LocalMantel

open scoped BigOperators
open Finset

variable {V I J : Type*} [DecidableEq V]

/-- Every component contributes its squared order in ordered pairs,
including its diagonal. Pairwise disjoint components contribute disjoint pairs. -/
theorem four_mul_sum_edges_le_near_pairs (indices : Finset I) (part : I → Finset V)
    (edges : I → ℕ) (near : Finset (V × V))
    (hdisjoint : (indices : Set I).PairwiseDisjoint part)
    (hmantel : ∀ i ∈ indices, 4 * edges i ≤ (part i).card ^ 2)
    (hnear : ∀ i ∈ indices, part i ×ˢ part i ⊆ near) :
    4 * (∑ i ∈ indices, edges i) ≤ near.card := by
  have hparts : (indices : Set I).PairwiseDisjoint (fun i => part i ×ˢ part i) := by
    intro i hi j hj hij
    exact Finset.disjoint_product.mpr (Or.inl (hdisjoint hi hj hij))
  calc
    4 * (∑ i ∈ indices, edges i) = ∑ i ∈ indices, 4 * edges i := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ indices, (part i).card ^ 2 := Finset.sum_le_sum hmantel
    _ = (indices.biUnion fun i => part i ×ˢ part i).card := by
      rw [Finset.card_biUnion hparts]
      simp [Finset.card_product, pow_two]
    _ ≤ near.card := Finset.card_le_card (Finset.biUnion_subset.mpr hnear)

/-- All diagonal near pairs together cost at most one pair per vertex. -/
theorem near_card_le_offDiag_add_order (vertices : Finset V) (near : Finset (V × V))
    (hnear : near ⊆ vertices ×ˢ vertices) :
    near.card ≤ (near.filter fun p => p.1 ≠ p.2).card + vertices.card := by
  let diag := vertices.image fun v => (v, v)
  have hdiag : (near.filter fun p => p.1 = p.2) ⊆ diag := by
    intro p hp
    obtain ⟨hpnear, heq⟩ := Finset.mem_filter.mp hp
    have hv := (Finset.mem_product.mp (hnear hpnear)).1
    exact Finset.mem_image.mpr ⟨p.1, hv, Prod.ext rfl heq⟩
  have hpart : (near.filter fun p => p.1 ≠ p.2).card +
      (near.filter fun p => p.1 = p.2).card = near.card := by
    convert (Finset.card_filter_add_card_filter_not
      (s := near) (p := fun p => p.1 ≠ p.2)) using 2; simp
  rw [← hpart]
  exact Nat.add_le_add_left ((Finset.card_le_card hdiag).trans Finset.card_image_le) _

/-- Summing the finite bound over equal-order samples gives the averaging step
in unnormalized form. Dividing by the sample count and order squared gives
the diagonal term of one over the sample order. -/
theorem sum_four_edges_le_sum_near_add_diagonal (samples : Finset J)
    (edgeCount nearOffDiagCount : J → ℕ) (order : ℕ)
    (hlocal : ∀ j ∈ samples, 4 * edgeCount j ≤ nearOffDiagCount j + order) :
    4 * (∑ j ∈ samples, edgeCount j) ≤
      (∑ j ∈ samples, nearOffDiagCount j) + samples.card * order := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ samples, (nearOffDiagCount j + order) := Finset.sum_le_sum hlocal
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- Normalized averages satisfy the diagonal correction of one over the sample order. -/
theorem normalized_average_bound (samples : Finset J) (edgeCount nearOffDiagCount : J → ℕ)
    (order : ℕ) (hsamples : 0 < samples.card) (horder : 0 < order)
    (hlocal : ∀ j ∈ samples, 4 * edgeCount j ≤ nearOffDiagCount j + order) :
    4 * (((∑ j ∈ samples, edgeCount j : ℕ) : ℚ) / ((samples.card : ℚ) * (order : ℚ)^2)) ≤
      ((∑ j ∈ samples, nearOffDiagCount j : ℕ) : ℚ) /
        ((samples.card : ℚ) * (order : ℚ)^2) + 1 / (order : ℚ) := by
  have h := sum_four_edges_le_sum_near_add_diagonal samples edgeCount nearOffDiagCount order hlocal
  have hcast :
      4 * ((∑ j ∈ samples, edgeCount j : ℕ) : ℚ) ≤
        ((∑ j ∈ samples, nearOffDiagCount j : ℕ) : ℚ) + (samples.card : ℚ) * (order : ℚ) := by
    exact_mod_cast h
  have hn : 0 < (samples.card : ℚ) := by exact_mod_cast hsamples
  have ho : 0 < (order : ℚ) := by exact_mod_cast horder
  have hdenom : 0 ≤ (samples.card : ℚ) * (order : ℚ)^2 :=
    mul_nonneg hn.le (sq_nonneg _)
  calc
    _ = (4 * ((∑ j ∈ samples, edgeCount j : ℕ) : ℚ)) /
        ((samples.card : ℚ) * (order : ℚ)^2) := by rw [mul_div_assoc]
    _ ≤ (((∑ j ∈ samples, nearOffDiagCount j : ℕ) : ℚ) + (samples.card : ℚ) * (order : ℚ)) /
        ((samples.card : ℚ) * (order : ℚ)^2) := div_le_div_of_nonneg_right hcast hdenom
    _ = _ := by field_simp [hn.ne', ho.ne']

/-- For samples of size L + 1, normalize by the number of ordered distinct
positions. The contribution of the L + 1 diagonal pairs is exactly 1 / L. -/
theorem normalized_distinct_position_bound
    (samples : Finset J) (edgeCount nearOffDiagCount : J → ℕ)
    (L : ℕ) (hsamples : 0 < samples.card) (hL : 0 < L)
    (hlocal : ∀ j ∈ samples, 4 * edgeCount j ≤ nearOffDiagCount j + (L + 1)) :
    4 * (((∑ j ∈ samples, edgeCount j : ℕ) : ℚ) /
        ((samples.card : ℚ) * ((L : ℚ) + 1) * (L : ℚ))) ≤
      ((∑ j ∈ samples, nearOffDiagCount j : ℕ) : ℚ) /
        ((samples.card : ℚ) * ((L : ℚ) + 1) * (L : ℚ)) + 1 / (L : ℚ) := by
  have h :=
    sum_four_edges_le_sum_near_add_diagonal samples edgeCount nearOffDiagCount (L + 1) hlocal
  have hcast :
      4 * ((∑ j ∈ samples, edgeCount j : ℕ) : ℚ) ≤
        ((∑ j ∈ samples, nearOffDiagCount j : ℕ) : ℚ) +
          (samples.card : ℚ) * ((L : ℚ) + 1) := by
    exact_mod_cast h
  have hn : 0 < (samples.card : ℚ) := by exact_mod_cast hsamples
  have hl : 0 < (L : ℚ) := by exact_mod_cast hL
  have hm : 0 < (L : ℚ) + 1 := add_pos hl zero_lt_one
  have hdenom : 0 ≤ (samples.card : ℚ) * ((L : ℚ) + 1) * (L : ℚ) :=
    mul_nonneg (mul_nonneg hn.le hm.le) hl.le
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right hcast hdenom).trans_eq ?_
  field_simp [hn.ne', hl.ne', hm.ne']

omit [DecidableEq V] in
/-- For two distinguished positions sampled independently from the same set,
each ordered pair of endpoints occurs once for every assignment of the remaining
positions. This includes coincident endpoints when the relation allows them. -/
theorem count_first_pair_relation {Rest : Type*} [Fintype Rest]
    (vertices : Finset V) (rel : V → V → Prop) [DecidableRel rel] :
    (((vertices ×ˢ vertices) ×ˢ (Finset.univ : Finset Rest)).filter
      fun sample => rel sample.1.1 sample.1.2).card =
    ((vertices ×ˢ vertices).filter fun pair => rel pair.1 pair.2).card * Fintype.card Rest := by
  rw [Finset.filter_product_left (p := fun pair : V × V => rel pair.1 pair.2),
    Finset.card_product, Finset.card_univ]

#print axioms four_mul_sum_edges_le_near_pairs
#print axioms near_card_le_offDiag_add_order
#print axioms sum_four_edges_le_sum_near_add_diagonal
#print axioms normalized_average_bound
#print axioms normalized_distinct_position_bound
#print axioms count_first_pair_relation

end Erdos77.LocalMantel
