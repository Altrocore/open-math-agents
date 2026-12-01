import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A finite maximizer giving simultaneous order bounds for all induced subsets. -/

namespace Erdos77.ReservoirExtraction

variable {α : Type*}

/-- The chosen subset maximizes the weighted order over every subset of the host. -/
structure IsReservoir (cap : Finset α → ℕ) (q : ℝ) (host V : Finset α) : Prop where
  subset : V ⊆ host
  nonempty : V.Nonempty
  maximizes : ∀ X ⊆ host, (X.card : ℝ) * q ^ cap X ≤ (V.card : ℝ) * q ^ cap V
  retained : (host.card : ℝ) * q ^ cap host ≤ (V.card : ℝ)
  drop : ∀ X ⊆ V, ∀ t : ℕ, cap X + t ≤ cap V → (X.card : ℝ) ≤ (V.card : ℝ) * q ^ t

/-- Maximize actual weighted cardinalities over the finite powerset. The cap may be any
natural-valued function; the simultaneous conclusion is conditional on each specified drop. -/
theorem exists_reservoir (cap : Finset α → ℕ) (host : Finset α) (hhost : host.Nonempty)
    {q : ℝ} (positive : 0 < q) (at_most_one : q ≤ 1) :
    ∃ V, IsReservoir cap q host V := by
  classical
  let score (X : Finset α) : ℝ := (X.card : ℝ) * q ^ cap X
  have host_mem : host ∈ host.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨V, mem, best⟩ := host.powerset.exists_max_image score ⟨host, host_mem⟩
  have host_score : 0 < score host := mul_pos (by exact_mod_cast hhost.card_pos) (pow_pos positive _)
  have V_score : 0 < score V := host_score.trans_le (best host host_mem)
  have V_nonempty : V.Nonempty := by
    by_contra! empty
    simp [empty, score] at V_score
  refine ⟨V, Finset.mem_powerset.mp mem, V_nonempty,
    fun X hX => best X (Finset.mem_powerset.mpr hX), ?_, ?_⟩
  · exact (best host host_mem).trans (by
      dsimp [score]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (pow_le_one₀ positive.le at_most_one (n := cap V))
          (by positivity : 0 ≤ (V.card : ℝ))))
  · intro X hX t hdrop
    apply le_of_mul_le_mul_right (a := q ^ cap X) _ (pow_pos positive _)
    calc
      (X.card : ℝ) * q ^ cap X ≤ (V.card : ℝ) * q ^ cap V :=
        best X (Finset.mem_powerset.mpr (hX.trans (Finset.mem_powerset.mp mem)))
      _ ≤ (V.card : ℝ) * q ^ (t + cap X) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one positive.le at_most_one
          (by omega : t + cap X ≤ cap V)) (by positivity)
      _ = ((V.card : ℝ) * q ^ t) * q ^ cap X := by rw [pow_add, mul_assoc]

/-- Equivalently one may use the full cap difference, including on empty subsets. -/
theorem IsReservoir.card_le_at_difference {cap : Finset α → ℕ} {q : ℝ} {host V : Finset α}
    (h : IsReservoir cap q host V) {X : Finset α} (inside : X ⊆ V) :
    (X.card : ℝ) ≤ (V.card : ℝ) * q ^ (cap V - cap X) := by
  by_cases hc : cap X ≤ cap V
  · exact h.drop X inside _ (by omega)
  · have zero : cap V - cap X = 0 := by omega
    simpa only [zero, pow_zero, mul_one] using
      (show (X.card : ℝ) ≤ (V.card : ℝ) by exact_mod_cast Finset.card_le_card inside)

/-- Sum of the two genuine clique numbers of the induced coloring, using Mathlib's `cliqueNum`. -/
noncomputable def twoColorCap (G : SimpleGraph α) (X : Finset α) : ℕ :=
  (G.induce (X : Set α)).cliqueNum + (Gᶜ.induce (X : Set α)).cliqueNum

/-- Every nonempty finite red-blue host has a reservoir for its actual two induced clique caps. -/
theorem exists_clique_reservoir (G : SimpleGraph α) (host : Finset α) (hhost : host.Nonempty)
    {q : ℝ} (positive : 0 < q) (at_most_one : q ≤ 1) :
    ∃ V, IsReservoir (twoColorCap G) q host V :=
  exists_reservoir _ host hhost positive at_most_one

#print axioms exists_reservoir
#print axioms IsReservoir.card_le_at_difference
#print axioms exists_clique_reservoir

end Erdos77.ReservoirExtraction
