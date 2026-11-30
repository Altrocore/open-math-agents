import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! A count of edge-free subsets obtained by branching on the vertices of an edge. -/

namespace Erdos77.ThresholdBranching

variable {α : Type*} [DecidableEq α]

/-- Subsets of size l containing no member of the finite edge family C. -/
def cleanSubsets (C : Finset (Finset α)) (S : Finset α) (l : ℕ) : Finset (Finset α) :=
  (S.powersetCard l).filter (fun U => (C.filter (fun E => E ⊆ U)).card = 0)

/-- If every subset of size greater than m contains an edge of size k, then
the number of clean l-subsets of a set of size m+j is at most k^j times m choose l. -/
theorem card_cleanSubsets_le
    (C : Finset (Finset α)) (S : Finset α) {m j k l : ℕ}
    (hS : S.card = m + j)
    (hedge : ∀ V ⊆ S, m < V.card → ∃ E ∈ C, E ⊆ V ∧ E.card = k) :
    (cleanSubsets C S l).card ≤ k ^ j * m.choose l := by
  have aux : ∀ (d : ℕ) (V : Finset α), V ⊆ S → V.card = m + d →
      (cleanSubsets C V l).card ≤ k ^ d * m.choose l := by
    intro d
    induction d with
    | zero =>
      intro V _ hV
      have hsub : cleanSubsets C V l ⊆ V.powersetCard l := Finset.filter_subset _ _
      simpa [hV] using Finset.card_le_card hsub
    | succ d ih =>
      intro V hVS hV
      obtain ⟨E, hEC, hEV, hEk⟩ := hedge V hVS (by omega)
      let branch (x : α) := cleanSubsets C (V.erase x) l
      have hcover : cleanSubsets C V l ⊆ E.biUnion branch := by
        intro U hU
        obtain ⟨hUpow, hclean⟩ := Finset.mem_filter.mp hU
        obtain ⟨hUV, hUl⟩ := Finset.mem_powersetCard.mp hUpow
        have hnot : ¬ E ⊆ U := by
          intro hEU
          have hmem : E ∈ C.filter (fun F => F ⊆ U) := Finset.mem_filter.mpr ⟨hEC, hEU⟩
          have hpos := Finset.card_pos.mpr ⟨E, hmem⟩
          omega
        obtain ⟨x, hxE, hxU⟩ := Finset.not_subset.mp hnot
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hxE, ?_⟩
        have hUerase : U ⊆ V.erase x := Finset.subset_erase.mpr ⟨hUV, hxU⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hUerase, hUl⟩, hclean⟩
      have hbranch : ∀ x ∈ E, (branch x).card ≤ k ^ d * m.choose l := by
        intro x hxE
        have hxV : x ∈ V := hEV hxE
        have hcount : (V.erase x).card = m + d := by
          rw [Finset.card_erase_of_mem hxV]
          omega
        exact ih (V.erase x) ((Finset.erase_subset _ _).trans hVS) hcount
      calc
        (cleanSubsets C V l).card ≤ (E.biUnion branch).card := Finset.card_le_card hcover
        _ ≤ E.card * (k ^ d * m.choose l) := Finset.card_biUnion_le_card_mul _ _ _ hbranch
        _ = k ^ (d + 1) * m.choose l := by
          simp [hEk, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact aux j S (fun _ hx => hx) hS

/-- It suffices to assume the edge condition at the exact threshold m+1. -/
theorem card_cleanSubsets_le_of_threshold
    (C : Finset (Finset α)) (S : Finset α) {m j k l : ℕ}
    (hS : S.card = m + j)
    (hthreshold : ∀ U ⊆ S, U.card = m + 1 → ∃ E ∈ C, E ⊆ U ∧ E.card = k) :
    (cleanSubsets C S l).card ≤ k ^ j * m.choose l := by
  apply card_cleanSubsets_le C S hS
  intro V hVS hmV
  obtain ⟨U, hUV, hcard⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ V.card by omega)
  obtain ⟨E, hEC, hEU, hEk⟩ := hthreshold U (hUV.trans hVS) hcard
  exact ⟨E, hEC, hEU.trans hUV, hEk⟩

end Erdos77.ThresholdBranching
