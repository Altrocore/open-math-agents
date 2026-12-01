import Mathlib.Combinatorics.SimpleGraph.Clique

/-! A deterministic obstruction to recoloring blue edges red.
The witnesses and the initial blue clique can be specified after deleting vertices. -/

open SimpleGraph

namespace Erdos77.PolarityRepair

variable {V : Type*} {G H : SimpleGraph V} {k l : ℕ} {C : Finset V}

/-- The blue clique survives, or a recolored edge completes a red witness
among the retained vertices. The two target clique sizes may differ. -/
theorem blue_clique_or_red_witness_on (kept : Set V) (hred : G ≤ H)
    (hblue : Gᶜ.IsNClique l C) (hkeep : (C : Set V) ⊆ kept)
    (hw : ∀ x ∈ C, ∀ y ∈ C, Gᶜ.Adj x y →
      ∃ W : Finset V, (W : Set V) ⊆ kept ∧ (G ⊔ edge x y).IsNClique k W) :
    (Hᶜ.IsNClique l C ∧ (C : Set V) ⊆ kept) ∨
      ∃ W : Finset V, (W : Set V) ⊆ kept ∧ H.IsNClique k W := by
  classical
  by_cases hchange : ∃ x ∈ C, ∃ y ∈ C, H.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hchange
    obtain ⟨W, hW, hcl⟩ := hw x hx y hy (hblue.1 hx hy hxy.ne)
    have hsub : G ⊔ edge x y ≤ H := sup_le hred ((H.edge_le_iff).mpr (Or.inr hxy))
    exact Or.inr ⟨W, hW, IsNClique.mono hsub hcl⟩
  · refine Or.inl ⟨⟨?_, hblue.2⟩, hkeep⟩
    intro x hx y hy hxy
    exact (H.compl_adj x y).mpr ⟨hxy, fun h => hchange ⟨x, hx, y, hy, h⟩⟩

/-- In particular, one-sided repairs cannot destroy all monochromatic
`k`-cliques when each edge of the specified blue clique has a red witness. -/
theorem blue_clique_or_red_clique (hred : G ≤ H) (hblue : Gᶜ.IsNClique k C)
    (hw : ∀ x ∈ C, ∀ y ∈ C, Gᶜ.Adj x y →
      ∃ W : Finset V, (G ⊔ edge x y).IsNClique k W) :
    Hᶜ.IsNClique k C ∨ ∃ W : Finset V, H.IsNClique k W := by
  have hall := blue_clique_or_red_witness_on Set.univ hred hblue (Set.subset_univ _) (by
    intro x hx y hy hxy
    obtain ⟨W, hW⟩ := hw x hx y hy hxy
    exact ⟨W, Set.subset_univ _, hW⟩)
  rcases hall with ⟨h, _⟩ | ⟨W, _, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨W, h⟩

#print axioms blue_clique_or_red_witness_on
#print axioms blue_clique_or_red_clique

end Erdos77.PolarityRepair
