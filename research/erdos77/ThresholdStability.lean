import RamseyTarget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The analytic implication from finite threshold stability bounds to Erdős 77.
The endpoint takes the two finite bounds for `R(n,n) - 1` as hypotheses.
-/

open Filter SimpleGraph
open scoped BigOperators Topology

namespace Erdos77

/-- The normalized sum of the log excesses weighted by the inverse clique size. -/
noncomputable def thresholdExcessAverage (P : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ (Finset.range n).filter (fun k => 3 ≤ k), Real.log (P k) / (k : ℝ)) / n

/-- Averaging two ratios that are at least one controls either log ratio. -/
theorem threshold_log_ratio_le_twice_log_mean {x y : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.log x ≤ 2 * Real.log ((x + y) / 2) := by
  have hp : 0 < (x + y) / 2 := by linarith
  have hsq : x ≤ ((x + y) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((x + y) / 2 - 1)]
  calc
    Real.log x ≤ Real.log (((x + y) / 2) ^ 2) :=
      Real.log_le_log (by linarith) hsq
    _ = 2 * Real.log ((x + y) / 2) := by norm_num [Real.log_pow]

private theorem threshold_log_comparison {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((diagonalRamsey n : ℝ) - 1) ≤ Real.log (diagonalRamsey n : ℝ) ∧
      Real.log (diagonalRamsey n : ℝ) ≤
        Real.log ((diagonalRamsey n : ℝ) - 1) + Real.log 2 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hRamsey : (n : ℝ) ≤ (diagonalRamsey n : ℝ) := by
    exact_mod_cast le_diagonalRamsey n
  have hM : 0 < (diagonalRamsey n : ℝ) - 1 := by linarith
  have hR : 0 < (diagonalRamsey n : ℝ) := by linarith
  refine ⟨Real.log_le_log hM (by linarith), ?_⟩
  rw [← Real.log_mul hM.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  exact Real.log_le_log hR (by linarith)

/-- The finite bounds for the extremal size also control the normalized Ramsey logarithm. -/
theorem thresholdStability_rate_bounds {n : ℕ} (hn : 3 ≤ n) {A B C : ℝ}
    (hlower : Real.log 2 - 2 * A - C / n ≤
      Real.log ((diagonalRamsey n : ℝ) - 1) / n)
    (hupper : Real.log ((diagonalRamsey n : ℝ) - 1) / n ≤
      Real.log 2 + Real.log ((n : ℝ) - 1) / n + Real.sqrt (8 * Real.log 2 * B)) :
    Real.log 2 - 2 * A - C / n ≤ ramseyRate n ∧
      ramseyRate n ≤ Real.log 2 + Real.log (n : ℝ) / n +
        Real.sqrt (8 * Real.log 2 * B) + Real.log 2 / n := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  obtain ⟨h₁, h₂⟩ := threshold_log_comparison hn
  have h₃ : Real.log ((n : ℝ) - 1) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  constructor
  · exact hlower.trans (div_le_div_of_nonneg_right h₁ hn0)
  · have hu := div_le_div_of_nonneg_right h₂ hn0
    rw [add_div] at hu
    have he := div_le_div_of_nonneg_right h₃ hn0
    unfold ramseyRate
    linarith

/-- Formal analytic endpoint using the two finite bounds as explicit hypotheses. -/
theorem tendsto_ramseyRoot_two_of_thresholdStability (P : ℕ → ℝ) (C : ℝ)
    (havg : Tendsto (thresholdExcessAverage P) atTop (𝓝 0))
    (hlower : ∀ n : ℕ, 3 ≤ n → Real.log 2 - 2 * thresholdExcessAverage P n - C / n ≤
      Real.log ((diagonalRamsey n : ℝ) - 1) / n)
    (hupper : ∀ n : ℕ, 3 ≤ n → Real.log ((diagonalRamsey n : ℝ) - 1) / n ≤
      Real.log 2 + Real.log ((n : ℝ) - 1) / n +
        Real.sqrt (8 * Real.log 2 * thresholdExcessAverage P (2 * n))) :
    Tendsto (fun n : ℕ => (diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 2) := by
  have htwo : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ 2 * n
    omega
  have hsqrt : Tendsto (fun n : ℕ =>
      Real.sqrt (8 * Real.log 2 * thresholdExcessAverage P (2 * n))) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n : ℕ => 8 * Real.log 2 * thresholdExcessAverage P (2 * n))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_const_nhds (x := 8 * Real.log 2)).mul (havg.comp htwo)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hscaled
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo : Tendsto (fun n : ℕ =>
      Real.log 2 - 2 * thresholdExcessAverage P n - C / n) atTop (𝓝 (Real.log 2)) := by
    have hscaled := (tendsto_const_nhds (x := (2 : ℝ))).mul havg
    simpa using ((tendsto_const_nhds (x := Real.log 2)).sub hscaled).sub
      (tendsto_const_div_atTop_nhds_zero_nat C)
  have hhi : Tendsto (fun n : ℕ =>
      Real.log 2 + Real.log (n : ℝ) / n +
        Real.sqrt (8 * Real.log 2 * thresholdExcessAverage P (2 * n)) +
          Real.log 2 / n) atTop (𝓝 (Real.log 2)) := by
    simpa using (((tendsto_const_nhds (x := Real.log 2)).add hlog).add hsqrt).add
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  have hrate : Tendsto ramseyRate atTop (𝓝 (Real.log 2)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      exact (thresholdStability_rate_bounds hn (hlower n hn) (hupper n hn)).1
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
      exact (thresholdStability_rate_bounds hn (hlower n hn) (hupper n hn)).2
  simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    (tendsto_ramseyRoot_iff_rate (Real.log 2)).2 hrate

end Erdos77
