import MixedAverage
import MixedCap
import MixedCounts
import PrimeRamsey
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! A sharp mixed-neighborhood inequality and its specialization to consecutive
diagonal Ramsey numbers. The edge density uses unordered distinct pairs. -/

namespace Erdos77.MixedRamsey

open SimpleGraph MixedCounts

variable {V : Type*} [Fintype V]

/-- Red edge density, normalized by the number of ordered distinct pairs. -/
noncomputable def redDensity (G : SimpleGraph V) : ℝ :=
  (∑ x, redDegree G x) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

theorem redDensity_eq_edge_count (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    redDensity G = 2 * (G.edgeFinset.card : ℝ) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  classical
  have hd (x : V) : redDegree G x = (G.degree x : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree x, G.neighborFinset_eq_filter]
    unfold redDegree
    congr 2
    ext z
    simp
  unfold redDensity
  simp_rw [hd]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  rfl

/-- Some mixed red-blue neighborhood meets the sharp density lower bound. -/
theorem exists_mixed_of_density (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) :
    ∃ x y, x ≠ y ∧
      ((Fintype.card V : ℝ) - 1) * redDensity G * (1 - redDensity G) ≤ mixed G x y :=
  MixedAverage.exists_mixed_ge hV (redDegree G) (mixed G) (degree_bounds G)
    (mixed_self G) (mixed_sub_swap G) (sum_mixed G)

/-- Every coloring avoiding monochromatic k-cliques gives a lower bound on
the Ramsey number at k-1, using its actual order and edge density. -/
theorem density_bound_of_cliqueFree {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) (hR : G.CliqueFree k) (hB : Gᶜ.CliqueFree k) :
    ((Fintype.card V : ℝ) - 1) * redDensity G * (1 - redDensity G) ≤
      (diagonalRamsey (k - 1) : ℝ) - 1 := by
  classical
  obtain ⟨x, y, _, hxy⟩ := exists_mixed_of_density G hV
  apply hxy.trans
  have h := MixedCap.mixed_filter_card_lt_diagonalRamsey hk G hR hB x y
  have hr : ((Finset.univ.filter fun z => G.Adj x z ∧ Gᶜ.Adj y z).card : ℝ) + 1 ≤
      (diagonalRamsey (k - 1) : ℝ) := by exact_mod_cast h
  change ((Finset.univ.filter fun z => G.Adj x z ∧ Gᶜ.Adj y z).card : ℝ) ≤ _
  linarith

/-- The consecutive diagonal Ramsey inequality, for every extremal coloring. -/
theorem consecutive_density_bound {k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin (diagonalRamsey k - 1))) (hR : G.CliqueFree k)
    (hB : Gᶜ.CliqueFree k) :
    ((diagonalRamsey k : ℝ) - 2) * redDensity G * (1 - redDensity G) ≤
      (diagonalRamsey (k - 1) : ℝ) - 1 := by
  have hl := Erdos77.le_diagonalRamsey k
  have hn : 2 ≤ Fintype.card (Fin (diagonalRamsey k - 1)) := by simp; omega
  have h := density_bound_of_cliqueFree (by omega) G hn hR hB
  simpa [Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ diagonalRamsey k),
    sub_sub, show (1 : ℝ) + 1 = 2 by norm_num] using h

/-- At each k at least three, such an extremal coloring exists. -/
theorem exists_extremal_density_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (diagonalRamsey k - 1)), G.CliqueFree k ∧ Gᶜ.CliqueFree k ∧
      ((diagonalRamsey k : ℝ) - 2) * redDensity G * (1 - redDensity G) ≤
        (diagonalRamsey (k - 1) : ℝ) - 1 := by
  obtain ⟨_, _, G, hR, hB⟩ := PrimeRamsey.classicalRamsey_extremal k k hk hk
  have cap (H : SimpleGraph (Fin (diagonalRamsey k - 1)))
      (hH : PrimeMarkers.CliqueCap H (k - 1)) : H.CliqueFree k := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
      (PrimeRamsey.cliqueCap_iff_cliqueFree_succ H (k - 1)).mp hH
  exact ⟨G, cap G hR, cap Gᶜ hB, consecutive_density_bound hk G (cap G hR) (cap Gᶜ hB)⟩

#print axioms exists_mixed_of_density
#print axioms consecutive_density_bound
#print axioms exists_extremal_density_bound

end Erdos77.MixedRamsey
