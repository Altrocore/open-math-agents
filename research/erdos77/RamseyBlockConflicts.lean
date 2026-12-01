import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.MinMax

namespace Erdos77

variable {V I C : Type*}

/-- A join conflicts when one entry differs from the entry at its representatives. -/
def blockConflict (color : V → V → C) (block : V → I) (rep : I → V)
    (i j : I) : Prop :=
  ∃ x y, block x = i ∧ block y = j ∧ color x y ≠ color (rep i) (rep j)

/-- A conflicting join contains a row disagreement on one side of the join. -/
theorem blockConflict_has_rowDisagreement
    {color : V → V → C} (hsymm : ∀ x y, color x y = color y x)
    {block : V → I} {rep : I → V} {i j : I}
    (h : blockConflict color block rep i j)
    (hrep : ∀ l, block (rep l) = l) :
    ∃ x z, ((block x = i ∧ block z = j) ∨ (block x = j ∧ block z = i)) ∧
      color x z ≠ color (rep (block x)) z := by
  classical
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  by_cases hrow : color x y = color (rep i) y
  · refine ⟨y, rep i, Or.inr ⟨hy, hrep i⟩, ?_⟩
    rw [hy, hsymm y (rep i), hsymm (rep j) (rep i), ← hrow]
    exact hxy
  · exact ⟨x, y, Or.inl ⟨hx, hy⟩, by rwa [hx]⟩

/-- Each conflict is charged to a distinct row disagreement, counting joins once. -/
theorem card_blockConflicts_le_card_rowDisagreements
    [Fintype V] [Fintype I] [LinearOrder I]
    (color : V → V → C) (hsymm : ∀ x y, color x y = color y x)
    (block : V → I) (rep : I → V) (hrep : ∀ l, block (rep l) = l)
    [DecidablePred (fun p : I × I => p.1 < p.2 ∧ blockConflict color block rep p.1 p.2)]
    [DecidablePred (fun p : V × V => color p.1 p.2 ≠ color (rep (block p.1)) p.2)] :
    (Finset.univ.filter (fun p : I × I => p.1 < p.2 ∧
      blockConflict color block rep p.1 p.2)).card ≤
    (Finset.univ.filter (fun p : V × V =>
      color p.1 p.2 ≠ color (rep (block p.1)) p.2)).card := by
  let charge : V × V → I × I := fun p =>
    (min (block p.1) (block p.2), max (block p.1) (block p.2))
  apply Finset.card_le_card_of_surjOn charge
  intro p hp
  obtain ⟨hlt, hconflict⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
  obtain ⟨x, z, hblocks, hrow⟩ := blockConflict_has_rowDisagreement hsymm hconflict hrep
  refine ⟨(x, z), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow⟩), ?_⟩
  rcases hblocks with ⟨hx, hz⟩ | ⟨hx, hz⟩
  · simp [charge, hx, hz, min_eq_left hlt.le, max_eq_right hlt.le]
  · simp [charge, hx, hz, min_eq_right hlt.le, max_eq_left hlt.le]

end Erdos77

#print axioms Erdos77.blockConflict_has_rowDisagreement
#print axioms Erdos77.card_blockConflicts_le_card_rowDisagreements
