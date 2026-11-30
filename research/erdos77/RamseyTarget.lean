import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Bounds for the normalized logarithm of the diagonal Ramsey number and its
exact relation to the root sequence in Erdős problem 77. -/

open Filter SimpleGraph
open scoped Topology

namespace Erdos77

private def ForcesClique (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)

private theorem diagonalRamsey_eq_inf (k : ℕ) :
    diagonalRamsey k = sInf {n | ForcesClique k n} := by
  classical
  simp only [diagonalRamsey, classicalRamsey, graphRamsey, ForcesClique, not_and_or,
    not_cliqueFree_iff_top_isContained]

private theorem forcesClique_four_pow (k : ℕ) : ForcesClique k (4 ^ k) := by
  classical
  intro G hfree
  let colour (s : Finset (Fin (4 ^ k))) := decide (G.IsClique (s : Set _))
  have hcolour (x y : Fin (4 ^ k)) (hxy : x ≠ y) :
      colour {x, y} = decide (G.Adj x y) := by
    simp [colour, hxy]
  have hsize : (k + k).choose k ≤ (Finset.univ : Finset (Fin (4 ^ k))).card := by
    simpa [Nat.centralBinom, two_mul] using Nat.centralBinom_le_four_pow k
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k colour Finset.univ hsize with
    ⟨S, _, hcard, hmono⟩ | ⟨S, _, hcard, hmono⟩
  · apply hfree.2 S
    refine ⟨?_, hcard⟩
    intro x hx y hy hxy
    have h := hmono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [hcolour x y hxy] at h
    exact ⟨hxy, of_decide_eq_false h⟩
  · apply hfree.1 S
    refine ⟨?_, hcard⟩
    intro x hx y hy hxy
    have h := hmono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [hcolour x y hxy] at h
    exact of_decide_eq_true h

private theorem forcesClique_diagonalRamsey (k : ℕ) : ForcesClique k (diagonalRamsey k) := by
  rw [diagonalRamsey_eq_inf]
  exact Nat.sInf_mem (s := {n | ForcesClique k n}) ⟨4 ^ k, forcesClique_four_pow k⟩

theorem diagonalRamsey_le_four_pow (k : ℕ) : diagonalRamsey k ≤ 4 ^ k := by
  rw [diagonalRamsey_eq_inf]
  exact Nat.sInf_le (forcesClique_four_pow k)

theorem le_diagonalRamsey (k : ℕ) : k ≤ diagonalRamsey k := by
  by_contra! h
  have hcard : Fintype.card (Fin (diagonalRamsey k)) < k := by simpa using h
  exact forcesClique_diagonalRamsey k ⊥
    ⟨cliqueFree_of_card_lt hcard, cliqueFree_of_card_lt hcard⟩

theorem diagonalRamsey_monotone : Monotone diagonalRamsey := by
  intro a b hab
  rw [diagonalRamsey_eq_inf a]
  apply Nat.sInf_le
  intro G hfree
  exact forcesClique_diagonalRamsey b G ⟨hfree.1.mono hab, hfree.2.mono hab⟩

noncomputable def ramseyRate (n : ℕ) : ℝ := Real.log (diagonalRamsey n : ℝ) / n

theorem ramseyRate_nonneg (n : ℕ) : 0 ≤ ramseyRate n :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem ramseyRate_le_log_four (n : ℕ) : ramseyRate n ≤ Real.log 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ramseyRate, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hpos : 0 < (diagonalRamsey n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_ne_zero hn).trans_le (le_diagonalRamsey n)
  have hub : (diagonalRamsey n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast diagonalRamsey_le_four_pow n
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_ne_zero hn))).2
  simpa [Real.log_pow, mul_comm] using Real.log_le_log hpos hub

theorem ramseyRate_weighted_monotone : Monotone (fun n : ℕ => (n : ℝ) * ramseyRate n) := by
  intro m n hmn
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using mul_nonneg (Nat.cast_nonneg n) (ramseyRate_nonneg n)
  have hn : n ≠ 0 := by omega
  have hpos : 0 < (diagonalRamsey m : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_ne_zero hm).trans_le (le_diagonalRamsey m)
  have hlog := Real.log_le_log hpos (Nat.cast_le.mpr (diagonalRamsey_monotone hmn))
  simpa [ramseyRate, mul_div_cancel₀, hm, hn, mul_comm] using hlog

theorem ramseyRoot_eq_exp_rate (n : ℕ) :
    (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ)) = Real.exp (ramseyRate n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ramseyRate]
  have hpos : 0 < (diagonalRamsey n : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_ne_zero hn).trans_le (le_diagonalRamsey n)
  rw [Real.rpow_def_of_pos hpos]
  simp [ramseyRate, div_eq_mul_inv]

theorem tendsto_ramseyRoot_iff_rate (L : ℝ) :
    Tendsto (fun n : ℕ => (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp L)) ↔
      Tendsto ramseyRate atTop (𝓝 L) := by
  simp_rw [ramseyRoot_eq_exp_rate]
  constructor
  · intro h
    have hlog := (Real.continuousAt_log (Real.exp_pos L).ne').tendsto.comp h
    simpa [Function.comp_def] using hlog
  · intro h
    exact Real.continuous_exp.continuousAt.tendsto.comp h

end Erdos77
