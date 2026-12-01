import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi

/-! Finite convex separation gives common marginals for two clique families
that meet every vertex partition in the respective parts. -/

namespace Erdos77.CommonCliqueMarginals

open scoped BigOperators Classical

variable {V L R : Type*} [Fintype V]

/-- The value of a coordinate weight on a finite-dimensional vector. -/
def weighted (w x : V → ℝ) : ℝ := ∑ v, w v * x v

private theorem functional_eq_weighted (f : (V → ℝ) →L[ℝ] ℝ) (x : V → ℝ) :
    f x = weighted (fun v => f (Pi.single v 1)) x := by
  classical
  calc
    f x = f (∑ v, Pi.single v (x v)) := by rw [LinearMap.sum_single_apply]
    _ = ∑ v, f (Pi.single v (x v)) := map_sum f _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have h : Pi.single v (x v) = x v • (Pi.single v 1 : V → ℝ) := by
        ext z
        by_cases hz : z = v <;> simp [hz]
      rw [h, map_smul]
      exact mul_comm _ _

/-- If no coordinate weight strictly separates two finite vector families,
there are finitely supported probability weights with equal means. -/
theorem common_weights [Fintype L] [Fintype R] (red : L → V → ℝ) (blue : R → V → ℝ)
    (threshold : ∀ (w : V → ℝ) (b : ℝ),
      (∃ i, b ≤ weighted w (red i)) ∨ (∃ j, weighted w (blue j) ≤ b)) :
    ∃ (left : Finset L) (right : Finset R) (p : L → ℝ) (q : R → ℝ),
      (∀ i ∈ left, 0 ≤ p i) ∧ (∀ j ∈ right, 0 ≤ q j) ∧
      (∑ i ∈ left, p i) = 1 ∧ (∑ j ∈ right, q j) = 1 ∧
      (∑ i ∈ left, p i • red i) = ∑ j ∈ right, q j • blue j := by
  classical
  have intersect : ¬ Disjoint (convexHull ℝ (Set.range red)) (convexHull ℝ (Set.range blue)) := by
    intro h
    obtain ⟨f, a, b, hred, hab, hblue⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ _) ((Set.finite_range red).isCompact_convexHull ℝ)
      (convex_convexHull ℝ _) ((Set.finite_range blue).isClosed_convexHull ℝ) h
    rcases threshold (fun v => f (Pi.single v 1)) a with ⟨i, hi⟩ | ⟨j, hj⟩
    · rw [← functional_eq_weighted f] at hi
      exact (hred (red i) (subset_convexHull ℝ _ (Set.mem_range_self i))).not_ge hi
    · rw [← functional_eq_weighted f] at hj
      exact (hab.trans (hblue (blue j) (subset_convexHull ℝ _ (Set.mem_range_self j)))).not_ge hj
  obtain ⟨point, hl, hr⟩ := Set.not_disjoint_iff.mp intersect
  rw [convexHull_range_eq_exists_affineCombination] at hl hr
  obtain ⟨left, p, hp, hpsum, hleft⟩ := hl
  obtain ⟨right, q, hq, hqsum, hright⟩ := hr
  rw [left.affineCombination_eq_linear_combination red p hpsum] at hleft
  rw [right.affineCombination_eq_linear_combination blue q hqsum] at hright
  exact ⟨left, right, p, q, hp, hq, hpsum, hqsum, hleft.trans hright.symm⟩

/-- The vector of vertex probabilities obtained by choosing a uniform
member of an r-element set. -/
noncomputable def cliqueVector (r : ℕ) (C : Finset V) (v : V) : ℝ :=
  if v ∈ C then (r : ℝ)⁻¹ else 0

private theorem weighted_cliqueVector (r : ℕ) (C : Finset V) (w : V → ℝ) :
    weighted w (cliqueVector r C) = (∑ v ∈ C, w v) / (r : ℝ) := by
  classical
  simp only [weighted, cliqueVector, mul_ite, mul_zero, ← Finset.sum_filter, ← Finset.sum_mul,
    div_eq_mul_inv]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- If every vertex partition contains a red family member in its first
part or a blue family member in its second part, the two families admit
probability laws with the same uniform-vertex marginal. -/
theorem clique_families_common_marginal_unequal
    (red blue : Finset (Finset V)) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (red_size : ∀ C ∈ red, C.card = r) (blue_size : ∀ C ∈ blue, C.card = s)
    (partition : ∀ S : V → Prop,
      (∃ C ∈ red, ∀ v ∈ C, S v) ∨ (∃ C ∈ blue, ∀ v ∈ C, ¬ S v)) :
    ∃ (left : Finset ↥red) (right : Finset ↥blue) (p : ↥red → ℝ) (q : ↥blue → ℝ),
      (∀ C ∈ left, 0 ≤ p C) ∧ (∀ C ∈ right, 0 ≤ q C) ∧
      (∑ C ∈ left, p C) = 1 ∧ (∑ C ∈ right, q C) = 1 ∧
      (∑ C ∈ left, p C • cliqueVector r C.val) =
        ∑ C ∈ right, q C • cliqueVector s C.val := by
  classical
  apply common_weights (fun C : ↥red => cliqueVector r C.val)
    (fun C : ↥blue => cliqueVector s C.val)
  intro w b
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rcases partition (fun v => b ≤ w v) with ⟨C, hC, hall⟩ | ⟨C, hC, hall⟩
  · left
    refine ⟨⟨C, hC⟩, ?_⟩
    rw [weighted_cliqueVector, le_div_iff₀ hr']
    calc
      b * (r : ℝ) = ∑ _v ∈ C, b := by simp [red_size C hC, mul_comm]
      _ ≤ ∑ v ∈ C, w v := Finset.sum_le_sum hall
  · right
    refine ⟨⟨C, hC⟩, ?_⟩
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    rw [weighted_cliqueVector, div_le_iff₀ hs']
    calc
      (∑ v ∈ C, w v) ≤ ∑ _v ∈ C, b :=
        Finset.sum_le_sum (fun v hv => le_of_not_ge (hall v hv))
      _ = b * (s : ℝ) := by simp [blue_size C hC, mul_comm]

/-- The equal-cardinality specialization of the common-marginal theorem. -/
theorem clique_families_common_marginal
    (red blue : Finset (Finset V)) (r : ℕ) (hr : 0 < r)
    (red_size : ∀ C ∈ red, C.card = r) (blue_size : ∀ C ∈ blue, C.card = r)
    (partition : ∀ S : V → Prop,
      (∃ C ∈ red, ∀ v ∈ C, S v) ∨ (∃ C ∈ blue, ∀ v ∈ C, ¬ S v)) :
    ∃ (left : Finset ↥red) (right : Finset ↥blue) (p : ↥red → ℝ) (q : ↥blue → ℝ),
      (∀ C ∈ left, 0 ≤ p C) ∧ (∀ C ∈ right, 0 ≤ q C) ∧
      (∑ C ∈ left, p C) = 1 ∧ (∑ C ∈ right, q C) = 1 ∧
      (∑ C ∈ left, p C • cliqueVector r C.val) =
        ∑ C ∈ right, q C • cliqueVector r C.val :=
  clique_families_common_marginal_unequal red blue r r hr hr red_size blue_size partition

#print axioms common_weights
#print axioms clique_families_common_marginal_unequal
#print axioms clique_families_common_marginal

end Erdos77.CommonCliqueMarginals
