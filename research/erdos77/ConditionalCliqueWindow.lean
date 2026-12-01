import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace Erdos77

variable {Ω ι : Type*} [DecidableEq Ω]

/-- The probability of an event under the uniform law on a finite population. -/
noncomputable def finiteEventProb (population event : Finset Ω) : ℝ :=
  ((population ∩ event).card : ℝ) / population.card

/-- If conditioning on `D` preserves the target probability, then conditioning
also on avoidance of the neighboring events loses at most the sum of their
conditional intersection probabilities. Here `D` is the population surviving
the nonneighbor constraints. -/
theorem finiteEventProb_avoid_neighbors_le_loss
    (ambient D E : Finset Ω) (neighbors : Finset ι) (F : ι → Finset Ω)
    (hD : finiteEventProb D E = finiteEventProb ambient E)
    (hsurvive : (D \ neighbors.biUnion F).Nonempty) :
    finiteEventProb ambient E -
      (∑ i ∈ neighbors, finiteEventProb D (E ∩ F i)) ≤
      finiteEventProb (D \ neighbors.biUnion F) E := by
  let B := neighbors.biUnion F
  have hpositive : 0 < ((D \ B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hsurvive
  have hdenom : ((D \ B).card : ℝ) ≤ D.card := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hDpositive : 0 < (D.card : ℝ) := hpositive.trans_le hdenom
  have hgood : (D ∩ E) \ B = (D \ B) ∩ E := by
    ext x
    simp [and_right_comm]
  have hbad : (D ∩ E) ∩ B = neighbors.biUnion (fun i => D ∩ (E ∩ F i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hDE, hB⟩ := Finset.mem_inter.mp hx
      obtain ⟨hDx, hEx⟩ := Finset.mem_inter.mp hDE
      obtain ⟨i, hi, hxF⟩ := Finset.mem_biUnion.mp hB
      exact Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_inter.mpr ⟨hDx, Finset.mem_inter.mpr ⟨hEx, hxF⟩⟩⟩
    · intro hx
      obtain ⟨i, hi, hxF⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hDx, hEx, hxF⟩ := Finset.mem_inter.mp hxF |>.imp_right Finset.mem_inter.mp
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hDx, hEx⟩, Finset.mem_biUnion.mpr ⟨i, hi, hxF⟩⟩
  have hcount :
      ((D ∩ E).card : ℝ) ≤ ((D \ B) ∩ E).card +
        ∑ i ∈ neighbors, ((D ∩ (E ∩ F i)).card : ℝ) := by
    have hsum : ((D ∩ E) ∩ B).card ≤ ∑ i ∈ neighbors, (D ∩ (E ∩ F i)).card := by
      rw [hbad]
      exact Finset.card_biUnion_le
    have hsplit := Finset.card_sdiff_add_card_inter (D ∩ E) B
    rw [hgood] at hsplit
    exact_mod_cast (hsplit.symm.le.trans (Nat.add_le_add_left hsum _))
  have hmass := div_le_div_of_nonneg_right hcount hDpositive.le
  rw [add_div, Finset.sum_div] at hmass
  have hshrink :
      (((D \ B) ∩ E).card : ℝ) / D.card ≤ finiteEventProb (D \ B) E :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpositive hdenom
  rw [← hD]
  unfold finiteEventProb
  exact sub_le_iff_le_add.mpr (hmass.trans (add_le_add hshrink le_rfl))

/-- Pointwise bounds on conditional intersections give the multiplicative
error bound used when exposing successive clique constraints. -/
theorem finiteEventProb_avoid_neighbors_ge
    (ambient D E : Finset Ω) (neighbors : Finset ι) (F : ι → Finset Ω)
    (error : ι → ℝ)
    (hD : finiteEventProb D E = finiteEventProb ambient E)
    (hsurvive : (D \ neighbors.biUnion F).Nonempty)
    (hcost : ∀ i ∈ neighbors,
      finiteEventProb D (E ∩ F i) ≤ finiteEventProb ambient E * error i) :
    finiteEventProb ambient E * (1 - ∑ i ∈ neighbors, error i) ≤
      finiteEventProb (D \ neighbors.biUnion F) E := by
  have hsum := Finset.sum_le_sum hcost
  rw [← Finset.mul_sum] at hsum
  rw [mul_sub, mul_one]
  exact (sub_le_sub_left hsum _).trans
    (finiteEventProb_avoid_neighbors_le_loss ambient D E neighbors F hD hsurvive)

#print axioms finiteEventProb_avoid_neighbors_le_loss
#print axioms finiteEventProb_avoid_neighbors_ge

end Erdos77
