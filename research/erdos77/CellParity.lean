import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

namespace Erdos77

variable {V I W : Type*}

/-- The XOR of the entries in each cell and column, expressed as a sum in `ZMod 2`. -/
noncomputable def cellParity [Fintype V] (block : V → I) (array : V → W → Bool)
    (i : I) (w : W) : ZMod 2 := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => block x = i),
    if array x w then 1 else 0

/-- Given identical cell parities, agreement away from the representatives forces
agreement on the entire array. -/
theorem eq_of_cellParity_eq_of_eq_off_reps [Fintype V]
    {block : V → I} {rep : I → V}
    {a b : V → W → Bool}
    (hparity : cellParity block a = cellParity block b)
    (hoff : ∀ x, rep (block x) ≠ x → a x = b x) :
    a = b := by
  classical
  funext x w
  by_cases hx : rep (block x) = x
  · let s := Finset.univ.filter (fun z : V => block z = block x)
    have hmem : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let f := fun z : V => if a z w then (1 : ZMod 2) else 0
    let g := fun z : V => if b z w then (1 : ZMod 2) else 0
    have hsum : s.sum f = s.sum g := congrFun (congrFun hparity (block x)) w
    have hrest : (s.erase x).sum f = (s.erase x).sum g := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨hne, hzs⟩ := Finset.mem_erase.mp hz
      have hzblock : block z = block x := (Finset.mem_filter.mp hzs).2
      have hzoff : rep (block z) ≠ z := by rwa [hzblock, hx, ne_comm]
      simp only [f, g, hoff z hzoff]
    rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem, hrest] at hsum
    have hbit : f x = g x := add_left_cancel hsum
    change (if a x w then (1 : ZMod 2) else 0) = (if b x w then 1 else 0) at hbit
    cases ha : a x w <;> cases hb : b x w <;> simp_all
  · exact congrFun (hoff x hx) w

/-- A fixed parity signature leaves at most one free bit per column for each
row outside the set of chosen cell representatives. -/
theorem card_cellParity_fiber_le [Fintype V] [Fintype I] [Fintype W]
    (block : V → I) (rep : I → V) (hrep : ∀ i, block (rep i) = i)
    (signature : I → W → ZMod 2) :
    Nat.card {a : V → W → Bool // cellParity block a = signature} ≤
      2 ^ ((Fintype.card V - Fintype.card I) * Fintype.card W) := by
  classical
  let same := fun x : V => rep (block x) = x
  let e : I ≃ {x : V // same x} :=
    { toFun := fun i => ⟨rep i, by simp [same, hrep]⟩
      invFun := fun x => block x.1
      left_inv := hrep
      right_inv := fun x => Subtype.ext x.2 }
  have hkept : Fintype.card {x : V // ¬same x} = Fintype.card V - Fintype.card I := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr e]
  let restrict : {a : V → W → Bool // cellParity block a = signature} →
      ({x : V // ¬same x} → W → Bool) := fun a x => a.1 x.1
  have hinj : Function.Injective restrict := by
    intro a b hab
    apply Subtype.ext
    apply eq_of_cellParity_eq_of_eq_off_reps (a.2.trans b.2.symm)
    intro x hx
    exact congrFun hab ⟨x, hx⟩
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ Fintype.card ({x : V // ¬same x} → W → Bool) :=
      Fintype.card_le_of_injective restrict hinj
    _ = _ := by simp [hkept, ← pow_mul, Nat.mul_comm]

#print axioms eq_of_cellParity_eq_of_eq_off_reps
#print axioms card_cellParity_fiber_le

end Erdos77
