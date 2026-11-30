import RamseyTarget

/-! A mixed red-blue neighborhood in a diagonal Ramsey coloring avoids the
preceding clique size in both colors. -/

namespace Erdos77.MixedCap

open SimpleGraph

/-- A graph avoiding both colors at a positive clique threshold has order
strictly below the corresponding diagonal Ramsey number. -/
theorem card_lt_diagonalRamsey {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph V) (hR : G.CliqueFree k) (hB : Gᶜ.CliqueFree k) :
    Fintype.card V < diagonalRamsey k := by
  classical
  let F : Set ℕ := {n | ∀ H : SimpleGraph (Fin n), ¬ (H.CliqueFree k ∧ Hᶜ.CliqueFree k)}
  have inf_eq : diagonalRamsey k = sInf F := by
    simp only [F, diagonalRamsey, classicalRamsey, graphRamsey, not_and_or,
      not_cliqueFree_iff_top_isContained]
  have inhabitedF : F.Nonempty := by
    by_contra! empty
    have zero : diagonalRamsey k = 0 := by simp [inf_eq, empty]
    have := Erdos77.le_diagonalRamsey k
    omega
  have force : diagonalRamsey k ∈ F := inf_eq ▸ Nat.sInf_mem inhabitedF
  by_contra! large
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (diagonalRamsey k)) ≤ Fintype.card V by simpa using large)
  let H := G.comap e
  let red : H ↪g G := SimpleGraph.Embedding.comap e G
  let blue : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv red
  exact force H ⟨CliqueFree.comap red.isContained hR, CliqueFree.comap blue.isContained hB⟩

/-- Every clique in this set extends in its own color by the appropriate
neighborhood vertex. The two neighborhood vertices need not be distinct. -/
theorem mixed_ncard_lt_diagonalRamsey {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph V) (hR : G.CliqueFree k) (hB : Gᶜ.CliqueFree k) (x y : V) :
    {z : V | G.Adj x z ∧ Gᶜ.Adj y z}.ncard < diagonalRamsey (k - 1) := by
  classical
  let S : Set V := {z | G.Adj x z ∧ Gᶜ.Adj y z}
  let _ := Fintype.ofFinite S
  have red : G.CliqueFreeOn S (k - 1) := by
    intro T hT hcl
    have extended := hcl.insert fun z hz => (hT hz).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at extended
    exact hR _ extended
  have blue : Gᶜ.CliqueFreeOn S (k - 1) := by
    intro T hT hcl
    have extended := hcl.insert fun z hz => (hT hz).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at extended
    exact hB _ extended
  have red' := (G.cliqueFree_induce_iff S _).mpr red
  have blue' := (Gᶜ.cliqueFree_induce_iff S _).mpr blue
  have comm : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext v w
    simp [Subtype.ext_iff]
  rw [← comm] at blue'
  change S.ncard < _
  rw [← Set.fintypeCard_eq_ncard S]
  exact card_lt_diagonalRamsey (by omega : 1 ≤ k - 1) (G.induce S) red' blue'

/-- Finset form for summing mixed-neighborhood sizes over vertex pairs. -/
theorem mixed_filter_card_lt_diagonalRamsey {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hR : G.CliqueFree k) (hB : Gᶜ.CliqueFree k) (x y : V) :
    (Finset.univ.filter fun z => G.Adj x z ∧ Gᶜ.Adj y z).card < diagonalRamsey (k - 1) := by
  rw [← Set.ncard_coe_finset]
  simpa using mixed_ncard_lt_diagonalRamsey hk G hR hB x y

/-- The mixed-neighborhood bound at the largest possible order. -/
theorem extremal_mixed_ncard_lt_diagonalRamsey {k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin (diagonalRamsey k - 1))) (hR : G.CliqueFree k)
    (hB : Gᶜ.CliqueFree k) (x y : Fin (diagonalRamsey k - 1)) :
    {z | G.Adj x z ∧ Gᶜ.Adj y z}.ncard < diagonalRamsey (k - 1) :=
  mixed_ncard_lt_diagonalRamsey (by omega) G hR hB x y

end Erdos77.MixedCap
