import Mathlib

open scoped BigOperators

namespace Erdos77.MixedCounts

variable {V : Type*} [Fintype V]

/-- The red degree, counted as a real number. -/
noncomputable def redDegree (G : SimpleGraph V) (x : V) : ℝ := by
  classical
  exact ((Finset.univ.filter fun z => G.Adj x z).card : ℝ)

/-- The cardinality of the intersection of the red neighborhood of x and blue neighborhood of y. -/
noncomputable def mixed (G : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact ((Finset.univ.filter fun z => G.Adj x z ∧ Gᶜ.Adj y z).card : ℝ)

private noncomputable def edge (G : SimpleGraph V) (x y : V) : ℝ := by
  classical
  exact if G.Adj x y then 1 else 0

omit [Fintype V] in
private theorem edge_comm (G : SimpleGraph V) (x y : V) :
    edge G x y = edge G y x := by
  classical
  simp only [edge, G.adj_comm x y]

omit [Fintype V] in
private theorem edge_compl (G : SimpleGraph V) (x y : V) [DecidableEq V] :
    edge Gᶜ x y = 1 - edge G x y - (if y = x then 1 else 0) := by
  classical
  by_cases h : y = x
  · subst y
    simp [edge]
  · by_cases ha : G.Adj x y <;> simp [edge, SimpleGraph.compl_adj, h, Ne.symm h, ha]

private theorem redDegree_sum (G : SimpleGraph V) (x : V) :
    redDegree G x = ∑ z, edge G x z := by
  classical
  simp [redDegree, edge]

private theorem mixed_sum (G : SimpleGraph V) (x y : V) :
    mixed G x y = ∑ z, edge G x z * edge Gᶜ y z := by
  classical
  unfold mixed
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hx : G.Adj x z <;> by_cases hy : Gᶜ.Adj y z <;> simp [edge, hx, hy]

theorem mixed_self (G : SimpleGraph V) (x : V) : mixed G x x = 0 := by
  classical
  simp [mixed, SimpleGraph.compl_adj, and_left_comm]

theorem mixed_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ mixed G x y := by
  unfold mixed
  positivity

private theorem redDegree_compl (G : SimpleGraph V) (x : V) :
    redDegree Gᶜ x = (Fintype.card V : ℝ) - 1 - redDegree G x := by
  classical
  simp_rw [redDegree_sum, edge_compl, Finset.sum_sub_distrib]
  simp
  ring

theorem degree_bounds (G : SimpleGraph V) (x : V) :
    0 ≤ redDegree G x ∧ redDegree G x ≤ (Fintype.card V : ℝ) - 1 := by
  have h (H : SimpleGraph V) : 0 ≤ redDegree H x := by
    unfold redDegree
    positivity
  exact ⟨h G, by linarith [h Gᶜ, redDegree_compl G x]⟩

private theorem mixed_expand (G : SimpleGraph V) (x y : V) :
    mixed G x y = redDegree G x - (∑ z, edge G x z * edge G y z) - edge G x y := by
  classical
  simp_rw [mixed_sum, edge_compl, mul_sub, mul_one, Finset.sum_sub_distrib]
  simp [redDegree_sum, mul_ite]

theorem mixed_sub_swap (G : SimpleGraph V) (x y : V) :
    mixed G x y - mixed G y x = redDegree G x - redDegree G y := by
  rw [mixed_expand G x y, mixed_expand G y x, edge_comm G y x]
  simp_rw [mul_comm (edge G y _) (edge G x _)]
  ring

theorem sum_mixed (G : SimpleGraph V) :
    ∑ x, ∑ y, mixed G x y =
      ∑ z, redDegree G z * ((Fintype.card V : ℝ) - 1 - redDegree G z) := by
  classical
  simp_rw [mixed_sum]
  calc
    ∑ x : V, ∑ y : V, ∑ z : V, edge G x z * edge Gᶜ y z
        = ∑ x : V, ∑ z : V, ∑ y : V, edge G x z * edge Gᶜ y z := by
            apply Finset.sum_congr rfl
            intro x _
            exact Finset.sum_comm
    _ = ∑ z : V, ∑ x : V, ∑ y : V, edge G x z * edge Gᶜ y z := Finset.sum_comm
    _ = ∑ z, redDegree G z * ((Fintype.card V : ℝ) - 1 - redDegree G z) := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← redDegree_compl G z]
          simp_rw [edge_comm G _ z, edge_comm Gᶜ _ z, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← redDegree_sum, ← redDegree_sum]

end Erdos77.MixedCounts
