import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Translation of binary polarity colors to a quotient and balance of lifts
inside each quotient fiber. -/

namespace Erdos77.PolarityQuotient

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- If the two forms agree on the subspace, their sum descends to the quotient. -/
def quotientForm (W : Submodule (ZMod 2) V) (b z : V →ₗ[ZMod 2] ZMod 2)
    (agree : ∀ w ∈ W, b w = z w) : (V ⧸ W) →ₗ[ZMod 2] ZMod 2 :=
  W.liftQ (b + z) (by
    intro w hw
    change b w + z w = 0
    rw [agree w hw, CharTwo.add_self_eq_zero])

variable {W : Submodule (ZMod 2) V} {b z : V →ₗ[ZMod 2] ZMod 2}

@[simp] theorem quotientForm_mkQ (agree : ∀ w ∈ W, b w = z w) (a : V) :
    quotientForm W b z agree (W.mkQ a) = b a + z a := rfl

/-- The same pointwise color rule covers diagonal labels and ordered edges. -/
theorem blue_iff_quotient (agree : ∀ w ∈ W, b w = z w) (a : V) :
    b a = 1 ↔ quotientForm W b z agree (W.mkQ a) = 1 + z a := by
  rw [quotientForm_mkQ, add_left_inj]

/-- The lifts of a given quotient vector with a specified value of the form. -/
def Fiber (W : Submodule (ZMod 2) V) (z : V →ₗ[ZMod 2] ZMod 2)
    (q : V ⧸ W) (c : ZMod 2) := {a : V // W.mkQ a = q ∧ z a = c}

/-- Adding a subspace vector reading one toggles the form and preserves
the quotient. Subtraction gives the inverse on the same fiber. -/
def translateFiber {w : V} (hw : w ∈ W) (hone : z w = 1)
    (q : V ⧸ W) (c : ZMod 2) : Fiber W z q c ≃ Fiber W z q (c + 1) := by
  have hzero : W.mkQ w = 0 := by
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hw
  exact
    { toFun := fun a => ⟨a.val + w, by
        exact ⟨by rw [map_add, a.property.1, hzero, add_zero],
          by rw [map_add, a.property.2, hone]⟩⟩
      invFun := fun a => ⟨a.val - w, by
        exact ⟨by rw [map_sub, a.property.1, hzero, sub_zero],
          by rw [map_sub, a.property.2, hone, add_sub_cancel_right]⟩⟩
      left_inv := fun a => Subtype.ext (add_sub_cancel_right a.val w)
      right_inv := fun a => Subtype.ext (sub_add_cancel a.val w) }

/-- A nonzero restriction gives equal counts of the two types of lifts
for each quotient vector in a finite binary module. -/
theorem balanced_fiber_card [Finite V] (hnonzero : ∃ w ∈ W, z w ≠ 0) (q : V ⧸ W) :
    Nat.card (Fiber W z q 0) = Nat.card (Fiber W z q 1) := by
  obtain ⟨w, hw, hval⟩ := hnonzero
  have hbinary : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  simpa using Nat.card_congr (translateFiber hw (hbinary _ hval) q 0)

#print axioms quotientForm_mkQ
#print axioms blue_iff_quotient
#print axioms translateFiber
#print axioms balanced_fiber_card

end Erdos77.PolarityQuotient
