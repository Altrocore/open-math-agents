import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.LiminfLimsup

/-! Numerical conversion of the CD3 profile exponent and the conditional transfer
from its finite Ramsey bound to the roots in the prize statement. -/
open Filter SimpleGraph
open scoped Topology

namespace Erdos77.DiagonalCertificate

noncomputable abbrev exponent : ℝ := 311814570403 / 250000000000
noncomputable abbrev upperBase : ℝ := 3480786527 / 1000000000

theorem exp_exponent_lt : Real.exp exponent < upperBase := by
  have h := Real.exp_bound' (x := exponent / 2)
    (by norm_num [exponent]) (by norm_num [exponent]) (n := 16) (by norm_num)
  have hdouble : Real.exp exponent = Real.exp (exponent / 2) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hdouble]
  norm_num [exponent, Finset.sum_range_succ, Nat.factorial] at h
  norm_num [exponent, upperBase]
  nlinarith [Real.exp_pos (311814570403 / 500000000000 : ℝ)]

/-- A positive constant and the integer ceiling disappear upon taking roots. -/
theorem consequences_of_bank_bound {C : ℝ} (hC : 1 ≤ C)
    (hbank : ∀ᶠ k : ℕ in atTop,
      diagonalRamsey k ≤ ⌈C * Real.exp (exponent * k)⌉₊) :
    limsup (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop ≤
      Real.exp exponent ∧
    ∀ᶠ k : ℕ in atTop, (diagonalRamsey k : ℝ) < upperBase ^ k := by
  let u (k : ℕ) := Real.exp (exponent + Real.log (C + 1) / k)
  have hpos : 0 < C + 1 := by linarith
  have hu : Tendsto u atTop (𝓝 (Real.exp exponent)) := by
    simpa [u] using ((tendsto_const_nhds (x := exponent)).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log (C + 1)))).rexp
  have hp : ∀ᶠ k : ℕ in atTop, (diagonalRamsey k : ℝ) ≤ u k ^ k := by
    filter_upwards [hbank, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have he : 1 ≤ Real.exp (exponent * k) := by
      apply Real.one_le_exp
      exact mul_nonneg (by norm_num [exponent]) (Nat.cast_nonneg _)
    have hpow : u k ^ k = (C + 1) * Real.exp (exponent * k) := by
      have heq : (k : ℝ) * (exponent + Real.log (C + 1) / k) =
          Real.log (C + 1) + exponent * k := by
        field_simp
        ring
      dsimp only [u]
      rw [← Real.exp_nat_mul, heq, Real.exp_add, Real.exp_log hpos]
    calc
      (diagonalRamsey k : ℝ) ≤ (⌈C * Real.exp (exponent * k)⌉₊ : ℕ) := by exact_mod_cast hk
      _ ≤ C * Real.exp (exponent * k) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.exp_pos _).le)).le
      _ ≤ u k ^ k := by rw [hpow]; linarith
  have hroot : (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) ≤ᶠ[atTop] u := by
    filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hk
      (show 0 ≤ 1 / (k : ℝ) by positivity)
    have hu0 : 0 ≤ u k := (Real.exp_pos _).le
    simpa [one_div, Real.pow_rpow_inv_natCast hu0 hkpos.ne'] using hpow
  constructor
  · rw [← hu.limsup_eq]
    exact limsup_le_limsup hroot
      (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun k =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _)) hu.isBoundedUnder_le
  · filter_upwards [hp, hu.eventually_lt_const exp_exponent_lt,
        eventually_gt_atTop (0 : ℕ)] with k hk hu' hkpos
    exact hk.trans_lt (pow_lt_pow_left₀ hu' (Real.exp_pos _).le hkpos.ne')

#print axioms exp_exponent_lt
#print axioms consequences_of_bank_bound
end Erdos77.DiagonalCertificate
