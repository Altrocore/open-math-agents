import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-! Counting common-neighborhood incidences in dependent random choice. -/

namespace Erdos77.RichCut

open scoped BigOperators Classical

variable {X Y B : Type*} [Fintype X] [Fintype Y] [Fintype B]

/-- Number of choices on the sampled side incident to a fixed object. -/
noncomputable def degree (link : X → Y → Prop) (x : X) : ℕ :=
  (Finset.univ.filter fun y => link x y).card

/-- Count objects incident to every entry of an ordered sample with replacement. -/
noncomputable def commonCount (link : X → Y → Prop) {d : ℕ} (sample : Fin d → Y) : ℕ :=
  (Finset.univ.filter fun x => ∀ i, link x (sample i)).card

omit [Fintype X] in
private theorem count_samples (link : X → Y → Prop) (x : X) (d : ℕ) :
    (Finset.univ.filter fun sample : Fin d → Y => ∀ i, link x (sample i)).card =
      degree link x ^ d := by
  let equiv : {sample : Fin d → Y // ∀ i, link x (sample i)} ≃
      (Fin d → {y : Y // link x y}) :=
    { toFun := fun sample i => ⟨sample.val i, sample.property i⟩
      invFun := fun sample => ⟨fun i => (sample i).val, fun i => (sample i).property⟩
      left_inv := by intro sample; cases sample; rfl
      right_inv := by intro sample; rfl }
  simpa [degree, Fintype.card_subtype, Fintype.card_fun] using Fintype.card_congr equiv

/-- Count incidences first by sample, then by the common neighbor. -/
theorem sum_commonCount_eq_sum_degree_pow (link : X → Y → Prop) (d : ℕ) :
    (∑ sample : Fin d → Y, commonCount link sample) = ∑ x : X, degree link x ^ d := by
  calc
    _ = ∑ sample : Fin d → Y, ∑ x : X, if ∀ i, link x (sample i) then (1 : ℕ) else 0 := by
      simp [commonCount]
    _ = ∑ x : X, ∑ sample : Fin d → Y, if ∀ i, link x (sample i) then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by simp [count_samples]

/-- A finite DRC bound without divisions. The objects indexed by B can be
the bad cliques on the first side. The hypotheses bound the survivors after
one deletion per bad clique and the common neighborhood of each bad clique. -/
theorem dependentRandomChoice_count (link : X → Y → Prop) (badLink : B → Y → Prop)
    (d bound badDegree : ℕ)
    (hdelete : ∀ sample : Fin d → Y, commonCount link sample ≤
      bound + commonCount badLink sample)
    (hdegree : ∀ b, degree badLink b ≤ badDegree) :
    (∑ x : X, degree link x ^ d) ≤
      Fintype.card Y ^ d * bound + Fintype.card B * badDegree ^ d := by
  rw [← sum_commonCount_eq_sum_degree_pow]
  calc
    _ ≤ ∑ sample : Fin d → Y, (bound + commonCount badLink sample) :=
      Finset.sum_le_sum fun sample _ => hdelete sample
    _ = Fintype.card Y ^ d * bound + ∑ b : B, degree badLink b ^ d := by
      rw [Finset.sum_add_distrib, sum_commonCount_eq_sum_degree_pow]
      simp
    _ ≤ _ := by
      apply Nat.add_le_add_left
      simpa using
        (Finset.sum_le_sum (s := (Finset.univ : Finset B)) fun b _ =>
          Nat.pow_le_pow_left (hdegree b) d)

end Erdos77.RichCut

#print axioms Erdos77.RichCut.sum_commonCount_eq_sum_degree_pow
#print axioms Erdos77.RichCut.dependentRandomChoice_count
