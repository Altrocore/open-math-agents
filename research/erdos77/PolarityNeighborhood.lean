import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod

/-! Projecting the ordered polarity labels to the kernel of an anchor form.
The identities are valid over any field, including `ZMod 2`. -/

namespace Erdos77.PolarityNeighborhood

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Projection along the anchor vector onto the kernel of its paired form. -/
def project (y : V →ₗ[K] K) (x : V) (h : y x = 1) : V →ₗ[K] y.ker :=
  (LinearMap.id - y.smulRight x).codRestrict y.ker (by
    intro a
    change y (a - y a • x) = 0
    simp [h])

@[simp] theorem project_val (y : V →ₗ[K] K) (x : V) (h : y x = 1) (a : V) :
    (project y x h a : V) = a - y a • x := rfl

/-- The projected vector and the omitted scalar are complementary linear coordinates. -/
def coordinates (y : V →ₗ[K] K) (x : V) (h : y x = 1) : V ≃ₗ[K] y.ker × K :=
  { (project y x h).prod y with
    invFun := fun p => (p.1 : V) + p.2 • x
    left_inv := fun a => sub_add_cancel a (y a • x)
    right_inv := by
      rintro ⟨u, c⟩
      have hu : y (u : V) = 0 := u.property
      apply Prod.ext
      · apply Subtype.ext
        change (u : V) + c • x - y ((u : V) + c • x) • x = u
        simp [hu, h]
      · change y ((u : V) + c • x) = c
        simp [hu, h] }

/-- The error in a projected pairing is the product of its omitted coordinates. -/
theorem projected_pairing (y b : V →ₗ[K] K) (x : V) (h : y x = 1) (a : V) :
    b.domRestrict y.ker (project y x h a) = b a - y a * b x := by
  change b (a - y a • x) = _
  simp

/-- The interval condition suffices simultaneously for every ordered edge
and every diagonal pairing. -/
theorem forward_pairings {I : Type*} [Preorder I] (y : V →ₗ[K] K) (x : V) (h : y x = 1)
    (a : I → V) (b : I → V →ₗ[K] K)
    (horder : ∀ i j, i ≤ j → y (a i) = 0 ∨ b j x = 0) :
    ∀ i j, i ≤ j → (b j).domRestrict y.ker (project y x h (a i)) = b j (a i) := by
  intro i j hij
  rw [projected_pairing]
  rcases horder i j hij with hi | hj
  · simp [hi]
  · simp [hj]

#print axioms project_val
#print axioms coordinates
#print axioms projected_pairing
#print axioms forward_pairings

end Erdos77.PolarityNeighborhood
