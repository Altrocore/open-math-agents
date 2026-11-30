import RamseyTarget
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-! A conditional lower bound for the exact sequence in problem 77. The two
inputs are the off-diagonal exponential lower bound on the ray (24n,32n)
and subexponential loss in moving to (28n,28n). -/

open Filter SimpleGraph
open scoped Topology

namespace Erdos77.DiagonalBalance

/-- Iteration of the two-color Diagonal Conjecture on one even fixed sum. -/
theorem midpoint_of_step_bound
    (hstep : ∀ s t : ℕ, 3 ≤ s → s ≤ t →
      classicalRamsey (s-1) (t+1) ≤ classicalRamsey s t)
    {n : ℕ} (hn : 0 < n) : classicalRamsey (24*n) (32*n) ≤ diagonalRamsey (28*n) := by
  have shift (i : ℕ) (hi : i ≤ 4*n) :
      classicalRamsey (28*n-i) (28*n+i) ≤ diagonalRamsey (28*n) := by
    induction i with
    | zero => simp [diagonalRamsey]
    | succ i ih =>
      have h := hstep (28*n-i) (28*n+i) (by omega) (by omega)
      exact h.trans (ih (by omega))
  simpa only [show 28*n-4*n = 24*n by omega, show 28*n+4*n = 32*n by omega] using
    shift (4*n) le_rfl

theorem liminf_of_ray_and_balance
    (hray : ∀ r : ℝ, r < 15*Real.log 2 → ∀ᶠ n : ℕ in atTop,
      r*n ≤ Real.log (classicalRamsey (24*n) (32*n) : ℝ))
    (hbalance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.log (classicalRamsey (24*n) (32*n) : ℝ) ≤
        Real.log (diagonalRamsey (28*n) : ℝ) + ε*n) :
    (2:ℝ)^(15/28:ℝ) ≤ liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))) atTop := by
  let u := fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))
  have hupper : atTop.IsCoboundedUnder (· ≥ ·) u := by
    apply isCoboundedUnder_ge_of_le (f := u) (x := Real.exp (Real.log 4)) (atTop : Filter ℕ)
    intro k
    exact (ramseyRoot_eq_exp_rate k).trans_le (Real.exp_le_exp.mpr (ramseyRate_le_log_four k))
  have hnonneg : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, (show ∀ᶠ k : ℕ in atTop, 0 ≤ u k from
      Eventually.of_forall (fun k => Real.rpow_nonneg (Nat.cast_nonneg (diagonalRamsey k)) _))⟩
  apply (le_liminf_iff hupper hnonneg).2
  intro c hc
  by_cases hc0 : c ≤ 0
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hR : 0 < diagonalRamsey k := hk.trans (le_diagonalRamsey _)
    exact hc0.trans_lt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _)
  have hcpos : 0 < c := lt_of_not_ge hc0
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at hc
  have hs : 28*Real.log c < 15*Real.log 2 := by
    have := (Real.log_lt_iff_lt_exp hcpos).mpr hc
    linarith
  let ε := (15*Real.log 2-28*Real.log c)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hr : 28*Real.log c + 2*ε < 15*Real.log 2 := by dsimp [ε]; linarith
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((hray _ hr).and (hbalance _ hε))
  obtain ⟨B,hB⟩ := exists_nat_gt (27*|Real.log c|/ε)
  filter_upwards [eventually_ge_atTop (28*(max A B + 1))] with k hk
  let n := k/28
  have hn : max A B + 1 ≤ n := by dsimp [n]; omega
  obtain ⟨hoff,hbal⟩ := hA n (by omega)
  have hnB : (B:ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hslack := (div_lt_iff₀ hε).1 (hB.trans_le hnB)
  have hround : (k:ℝ) ≤ 28*(n:ℝ)+27 := by exact_mod_cast (show k ≤ 28*n+27 by dsimp [n]; omega)
  have hle : 28*n ≤ k := by dsimp [n]; omega
  have hle' : 28*(n:ℝ) ≤ k := by exact_mod_cast hle
  have herr := mul_le_mul_of_nonneg_right (show (k:ℝ)-28*n ≤ 27 by linarith) (abs_nonneg (Real.log c))
  have herr' := mul_le_mul_of_nonneg_left (le_abs_self (Real.log c)) (show 0 ≤ (k:ℝ)-28*n by linarith)
  have hpos : 0 < diagonalRamsey (28*n) := (show 0 < 28*n by omega).trans_le (le_diagonalRamsey _)
  have hm := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (diagonalRamsey_monotone hle))
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  change c < (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))
  rw [ramseyRoot_eq_exp_rate, ← Real.log_lt_iff_lt_exp hcpos]
  apply (lt_div_iff₀ hkpos).2
  linarith only [hoff,hbal,hslack,herr,herr',hm]

#print axioms midpoint_of_step_bound
#print axioms liminf_of_ray_and_balance
end Erdos77.DiagonalBalance
