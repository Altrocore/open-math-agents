import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SetFamily.Shatter

namespace Erdos77

variable {V : Type*} [DecidableEq V]

/-- A row records the vertices with red incident edges from a new vertex.
It is legal through size `s + 2` if it cannot extend any old monochromatic
`(s + 1)`-clique in the matching color. -/
def StarRowLegal (color : V → V → Bool) (s : ℕ) (row : Finset V) : Prop :=
  ∀ (C : Finset V) (b : Bool), C.card = s + 1 →
    (∀ ⦃u v⦄, u ∈ C → v ∈ C → u ≠ v → color u v = b) →
    ¬ ∀ v ∈ C, (v ∈ row ↔ b = true)

/-- A shattered set contains no monochromatic clique of size `s + 1`.
Such a clique would have a matching all-one-color trace in a legal row. -/
theorem shattered_starRows_avoid
    {color : V → V → Bool} {s : ℕ} {rows : Finset (Finset V)}
    (hlegal : ∀ row ∈ rows, StarRowLegal color s row)
    {A : Finset V} (hA : rows.Shatters A)
    (C : Finset V) (b : Bool) (hC : C ⊆ A) (hcard : C.card = s + 1) :
    ¬ (∀ ⦃u v⦄, u ∈ C → v ∈ C → u ≠ v → color u v = b) := by
  intro hmono
  have htrace := hA.mono_right hC
  cases b
  · obtain ⟨row, hrow, hnone⟩ := htrace (Finset.empty_subset C)
    apply hlegal row hrow C false hcard hmono
    intro v hv
    have hnot : v ∉ row := by
      intro hvr
      have h := Finset.mem_inter.mpr ⟨hv, hvr⟩
      rw [hnone] at h
      exact Finset.notMem_empty v h
    simp [hnot]
  · obtain ⟨row, hrow, hsubset⟩ := htrace.exists_superset
    apply hlegal row hrow C true hcard hmono
    intro v hv
    simp [hsubset hv]

/-- The number of legal rows is at most the number of old vertex subsets
avoiding monochromatic `(s + 1)`-cliques. -/
theorem card_starRows_le_card_avoidingSets [Fintype V]
    {color : V → V → Bool} {s : ℕ} {rows : Finset (Finset V)}
    (hlegal : ∀ row ∈ rows, StarRowLegal color s row) :
    rows.card ≤ (Finset.univ.filter (fun A : Finset V =>
      ∀ (C : Finset V) (b : Bool), C ⊆ A → C.card = s + 1 →
        ¬ (∀ ⦃u v⦄, u ∈ C → v ∈ C → u ≠ v → color u v = b))).card := by
  apply (Finset.card_le_card_shatterer rows).trans
  apply Finset.card_le_card
  intro A hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C b =>
    shattered_starRows_avoid hlegal (Finset.mem_shatterer.mp hA) C b⟩

/-- If all avoiding induced sets have size at most `M`, the number of
legal rows is bounded by the Sauer–Shelah sum through `M`. At a Ramsey
threshold one may take `M = R(s + 1, s + 1) - 1`. -/
theorem card_starRows_le_sauerShelah [Fintype V]
    {color : V → V → Bool} {s M : ℕ} {rows : Finset (Finset V)}
    (hlegal : ∀ row ∈ rows, StarRowLegal color s row)
    (hRamsey : ∀ A : Finset V,
      (∀ (C : Finset V) (b : Bool), C ⊆ A → C.card = s + 1 →
        ¬ (∀ ⦃u v⦄, u ∈ C → v ∈ C → u ≠ v → color u v = b)) → A.card ≤ M) :
    rows.card ≤ ∑ d ∈ Finset.Iic M, (Fintype.card V).choose d := by
  have hvc : rows.vcDim ≤ M := by
    apply Finset.sup_le
    intro A hA
    exact hRamsey A (shattered_starRows_avoid hlegal (Finset.mem_shatterer.mp hA))
  apply (Finset.card_le_card_shatterer rows).trans
  apply Finset.card_shatterer_le_sum_vcDim.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hvc)
    (fun _ _ _ => Nat.zero_le _)

#print axioms shattered_starRows_avoid
#print axioms card_starRows_le_card_avoidingSets
#print axioms card_starRows_le_sauerShelah

end Erdos77
