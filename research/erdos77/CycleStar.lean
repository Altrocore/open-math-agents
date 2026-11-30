import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! Match counts for a star attached to the red five-cycle and its blue complement. -/

namespace Erdos77.CycleStar

/-- Red triangles through the star center. A true label denotes a red spoke. -/
def redMatches (label : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun i => label i = true ∧ label (i + 1) = true).card

/-- Blue triangles through the star center. The blue edges have cyclic step two. -/
def blueMatches (label : Fin 5 → Bool) : ℕ :=
  (Finset.univ.filter fun i => label i = false ∧ label (i + 2) = false).card

set_option maxRecDepth 10000 in
/-- Every assignment of the five spokes gives at least two monochromatic triangles. -/
theorem two_le_total : ∀ label : Fin 5 → Bool, 2 ≤ redMatches label + blueMatches label := by
  decide +kernel

private def redWitness (i : Fin 5) : Bool := decide (i.val < 3)

private def blueWitness (i : Fin 5) : Bool := decide (i = 0 ∨ i = 2)

/-- A red-only minimizing assignment. -/
theorem exists_red_only : ∃ label : Fin 5 → Bool, redMatches label = 2 ∧ blueMatches label = 0 :=
  ⟨redWitness, by decide +kernel⟩

/-- A blue-only minimizing assignment. -/
theorem exists_blue_only : ∃ label : Fin 5 → Bool, redMatches label = 0 ∧ blueMatches label = 2 :=
  ⟨blueWitness, by decide +kernel⟩

/-- The exact weighted lower bound, for uniform costs within each match color. -/
theorem weighted_lower (label : Fin 5 → Bool) (redCost blueCost : ℕ) :
    2 * min redCost blueCost ≤ redMatches label * redCost + blueMatches label * blueCost := by
  calc
    2 * min redCost blueCost ≤ (redMatches label + blueMatches label) * min redCost blueCost :=
      Nat.mul_le_mul_right _ (two_le_total label)
    _ ≤ redMatches label * redCost + blueMatches label * blueCost := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
        (Nat.mul_le_mul_left _ (min_le_right _ _))

/-- One can attain the weighted lower bound using only the cheaper match color. -/
theorem exists_weighted_eq (redCost blueCost : ℕ) :
    ∃ label : Fin 5 → Bool,
      redMatches label * redCost + blueMatches label * blueCost = 2 * min redCost blueCost := by
  rcases le_total redCost blueCost with h | h
  · obtain ⟨label, hred, hblue⟩ := exists_red_only
    exact ⟨label, by simp [hred, hblue, min_eq_left h]⟩
  · obtain ⟨label, hred, hblue⟩ := exists_blue_only
    exact ⟨label, by simp [hred, hblue, min_eq_right h]⟩

end Erdos77.CycleStar
