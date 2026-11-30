import Mathlib.Tactic

/-! Arithmetic for the biased blow-up of a 42-vertex Ramsey coloring.
    The graph-specific neighborhood bounds remain explicit hypotheses. -/

namespace Erdos77.FourCliqueSavings

/-- The saving against the fair collision ceiling, minus the multiple of the
    triangle identity that vanishes after summing over vertices. -/
def adjusted (D a b t : ℚ) : ℚ :=
  let g := (D - 17) * (24 - D)
  9 * g + 12 * (a - b) * t + (2 * D - 41) * (6 * t + 4 * t ^ 3) -
    369 * t ^ 2 - ((1 / 2 + t) ^ 6 + (1 / 2 - t) ^ 6 - 1 / 32) -
    9 / 10 * (a + b - (208 - 3 / 2 * g))

/-- A fixed bias per larger degree suffices for a saving of at least 97.
    Here a and b count monochromatic triangles through the vertex in the
    larger- and smaller-degree colors respectively. -/
theorem profile_certificate (D a b : ℚ) (h :
    (D = 24 ∧ 116 ≤ a ∧ b ≤ 79) ∨ (D = 23 ∧ 101 ≤ a ∧ b ≤ 85) ∨
    (D = 22 ∧ b ≤ 92) ∨ (D = 21 ∧ b ≤ 100)) :
    97 ≤ adjusted D a b (if 23 ≤ D then 1 / 4 else 3 / 40) := by
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩
  all_goals norm_num [adjusted] <;> linarith

/-- Exact ceiling step from the density estimate and the 42 vertex savings. -/
theorem count_of_density (s : ℕ)
    (h : (42 : ℚ)^4 * 100 / 3377 ≤
      24 * (s : ℚ) + (18 * 2912 + 5 / 2 * 861 + 42 / 32) - 42 * 97) :
    1736 ≤ s := by
  by_contra! hsmall
  have hs : (s : ℚ) ≤ 1735 := by
    exact_mod_cast (show s ≤ 1735 by omega)
  linarith

end Erdos77.FourCliqueSavings
