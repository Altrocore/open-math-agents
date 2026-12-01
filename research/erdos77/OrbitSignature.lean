import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin

namespace Erdos77

variable {F I : Type*} [Fintype I] {p r M : ℕ}

/-- Every edge between distinct vertices in the set has the given color. -/
def OrbitMono {V : Type*} (c : V → V → Bool) (b : Bool) (C : Finset V) : Prop :=
  ∀ ⦃u v⦄, u ∈ C → v ∈ C → u ≠ v → c u v = b

/-- A directed difference consists of the orbit indices red at the first
fixed vertex and blue at the second. -/
def directedOrbitDifference (row : F → I → Bool) (x y : F) : Finset I :=
  Finset.univ.filter (fun i => row x i = true ∧ row y i = false)

/-- In an avoiding coloring, the moving vertices in a directed difference
cannot contain a monochromatic clique one vertex below the threshold. -/
theorem directedOrbitDifference_avoids
    {c : F ⊕ (I × Fin p) → F ⊕ (I × Fin p) → Bool}
    (hsymm : ∀ u v, c u v = c v u)
    {row : F → I → Bool}
    (hrow : ∀ f i j, c (.inl f) (.inr (i, j)) = row f i)
    (havoid : ∀ b C, C.card = r + 1 → ¬ OrbitMono c b C)
    (x y : F) (b : Bool) (C : Finset (I × Fin p))
    (hC : C ⊆ (directedOrbitDifference row x y).product Finset.univ)
    (hcard : C.card = r) :
    ¬ OrbitMono (fun u v => c (.inr u) (.inr v)) b C := by
  classical
  intro hmono
  let root := if b then x else y
  have hedge (v : I × Fin p) (hv : v ∈ C) : c (.inl root) (.inr v) = b := by
    have hdir := ((Finset.mem_filter.mp (Finset.mem_product.mp (hC hv)).1).2)
    rw [hrow root v.1 v.2]
    cases b
    · exact hdir.2
    · exact hdir.1
  let base : Finset (F ⊕ (I × Fin p)) := C.map Function.Embedding.inr
  have hroot : Sum.inl root ∉ base := by
    simp [base, Finset.mem_map, Function.Embedding.inr]
  apply havoid b (insert (.inl root) base)
  · rw [Finset.card_insert_of_notMem hroot, Finset.card_map, hcard]
  · intro u v hu hv huv
    rcases Finset.mem_insert.mp hu with hu | hu
    · subst u
      rcases Finset.mem_insert.mp hv with hv | hv
      · exact (huv hv.symm).elim
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
        exact hedge j hj
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      rcases Finset.mem_insert.mp hv with hv | hv
      · subst v
        rw [hsymm]
        exact hedge i hi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
        exact hmono hi hj (fun h => huv (congrArg Sum.inr h))

/-- Each orbit in the directed difference accounts for `p` distinct moving
vertices in an avoiding induced coloring. The Ramsey hypothesis applies to
the moving vertices with the inherited edge colors. -/
theorem card_directedOrbitDifference_mul_le
    {c : F ⊕ (I × Fin p) → F ⊕ (I × Fin p) → Bool}
    (hsymm : ∀ u v, c u v = c v u)
    {row : F → I → Bool}
    (hrow : ∀ f i j, c (.inl f) (.inr (i, j)) = row f i)
    (havoid : ∀ b C, C.card = r + 1 → ¬ OrbitMono c b C)
    (hRamsey : ∀ U : Finset (I × Fin p),
      (∀ b (C : Finset (I × Fin p)), C ⊆ U → C.card = r →
        ¬ OrbitMono (fun u v => c (.inr u) (.inr v)) b C) → U.card ≤ M)
    (x y : F) :
    p * (directedOrbitDifference row x y).card ≤ M := by
  have h := hRamsey ((directedOrbitDifference row x y).product Finset.univ)
    (directedOrbitDifference_avoids hsymm hrow havoid x y)
  simpa [Finset.card_product, Nat.mul_comm] using h

/-- When a single orbit is larger than the Ramsey bound at the lower
threshold, two fixed-point signatures cannot disagree in either direction. -/
theorem orbitSignatures_eq_of_large_orbit
    {row : F → I → Bool}
    (hbound : ∀ x y, p * (directedOrbitDifference row x y).card ≤ M)
    (hp : M < p) (x y : F) : row x = row y := by
  have hno (x' y' : F) (i : I) (hx : row x' i = true) (hy : row y' i = false) :
      False := by
    have hi : i ∈ directedOrbitDifference row x' y' := by
      simp [directedOrbitDifference, hx, hy]
    have hcard := Finset.card_pos.mpr ⟨i, hi⟩
    have hle : p ≤ p * (directedOrbitDifference row x' y').card := by
      simpa using Nat.mul_le_mul_left p hcard
    exact (Nat.not_lt_of_ge (hle.trans (hbound x' y'))) hp
  funext i
  cases hx : row x i <;> cases hy : row y i
  · rfl
  · exact (hno y x i hy hx).elim
  · exact (hno x y i hx hy).elim
  · rfl

#print axioms directedOrbitDifference_avoids
#print axioms card_directedOrbitDifference_mul_le
#print axioms orbitSignatures_eq_of_large_orbit

end Erdos77
