import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Deletion bounds for a finite family of nonempty edges on a finite vertex set. -/

namespace Erdos77.ThresholdDeletion

variable {α : Type*} [DecidableEq α]

/-- The edges of the family contained in a given vertex set. -/
def edgesWithin (C : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  C.filter (fun e => e ⊆ S)

private theorem edgesWithin_mono (C : Finset (Finset α)) {U S : Finset α}
    (hUS : U ⊆ S) : edgesWithin C U ⊆ edgesWithin C S := by
  intro e he
  obtain ⟨heC, heU⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨heC, heU.trans hUS⟩

/-- If every set of size R contains at least h edges and h is positive,
each additional vertex contributes
at least one further edge to the lower bound. -/
theorem add_card_sub_le_edgesWithin_card
    (C : Finset (Finset α)) (S : Finset α) {R h : ℕ}
    (hne : ∀ e ∈ C, e.Nonempty) (hh : 0 < h) (hRS : R ≤ S.card)
    (hlocal : ∀ U ⊆ S, U.card = R → h ≤ (edgesWithin C U).card) :
    h + (S.card - R) ≤ (edgesWithin C S).card := by
  have aux : ∀ (d : ℕ) (V : Finset α), V.card = R + d →
      (∀ U ⊆ V, U.card = R → h ≤ (edgesWithin C U).card) →
      h + d ≤ (edgesWithin C V).card := by
    intro d
    induction d with
    | zero =>
      intro V hV hVlocal
      simpa using hVlocal V (fun _ hv => hv) (by simpa using hV)
    | succ d ih =>
      intro V hV hVlocal
      obtain ⟨U, hUV, hU⟩ := Finset.exists_subset_card_eq (show R ≤ V.card by omega)
      have hpos : 0 < (edgesWithin C V).card :=
        hh.trans_le ((hVlocal U hUV hU).trans (Finset.card_le_card (edgesWithin_mono C hUV)))
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨heC, heV⟩ := Finset.mem_filter.mp he
      obtain ⟨x, hx⟩ := hne e heC
      have hxV : x ∈ V := heV hx
      have hsub : V.erase x ⊆ V := Finset.erase_subset _ _
      have hcount : (V.erase x).card = R + d := by
        rw [Finset.card_erase_of_mem hxV]
        omega
      have hrest := ih (V.erase x) hcount (fun W hW => hVlocal W (hW.trans hsub))
      have hsurvives : edgesWithin C (V.erase x) ⊆ (edgesWithin C V).erase e := by
        intro f hf
        apply Finset.mem_erase.mpr
        refine ⟨?_, edgesWithin_mono C hsub hf⟩
        rintro rfl
        exact Finset.notMem_erase x V ((Finset.mem_filter.mp hf).2 hx)
      have hbound := Finset.card_le_card hsurvives
      rw [Finset.card_erase_of_mem he] at hbound
      omega
  exact aux (S.card - R) S (by omega) hlocal

/-- A finite set whose edge-free subsets all have size at most (m)
contains at least (|S|-m) edges of the family. -/
theorem card_sub_le_edgesWithin_card_of_free
    (C : Finset (Finset α)) (S : Finset α) (m : ℕ)
    (hne : ∀ e ∈ C, e.Nonempty)
    (hfree : ∀ U ⊆ S, (edgesWithin C U).card = 0 → U.card ≤ m) :
    S.card - m ≤ (edgesWithin C S).card := by
  by_cases hSM : S.card ≤ m
  · simp [Nat.sub_eq_zero_of_le hSM]
  · have hlocal : ∀ U ⊆ S, U.card = m + 1 → 1 ≤ (edgesWithin C U).card := by
      intro U hUS hU
      by_contra h
      have hb := hfree U hUS (by omega)
      omega
    have hb := add_card_sub_le_edgesWithin_card C S hne (by decide : 0 < (1 : ℕ))
      (show m + 1 ≤ S.card by omega) hlocal
    omega

end Erdos77.ThresholdDeletion
