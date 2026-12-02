import RamseyTarget
import Mathlib.Tactic.Linarith

/-! Each error tolerance may use its own arithmetic progression of multiples.
Monotonicity of the unnormalized logarithm transfers the two endpoint estimates
to the intervening indices. -/

open Filter
open scoped Topology

namespace Erdos77.MultiplierEnvelope

/-- A gap of width `K` in either direction costs at most `K * C` before
division by `n`, for any rate bounded between zero and `C`. -/
theorem weighted_bracket {f : ℕ → ℝ} {C : ℝ} (hbound : ∀ i, 0 ≤ f i ∧ f i ≤ C)
    (hmono : Monotone (fun i : ℕ => (i : ℝ) * f i)) {a n b K : ℕ}
    (han : a ≤ n) (hnb : n ≤ b) (hgap₁ : n ≤ a+K) (hgap₂ : b ≤ n+K) :
    (n : ℝ) * (f a - f n) ≤ K * C ∧ (n : ℝ) * (f n - f b) ≤ K * C := by
  have hlo : (a : ℝ) * f a ≤ n * f n := hmono han
  have hhi : (n : ℝ) * f n ≤ b * f b := hmono hnb
  have hga : (n : ℝ) ≤ a + K := by exact_mod_cast hgap₁
  have hgb : (b : ℝ) ≤ n + K := by exact_mod_cast hgap₂
  constructor
  · calc
      _ ≤ ((n : ℝ) - a) * f a := by nlinarith only [hlo]
      _ ≤ (K : ℝ) * C := mul_le_mul (by linarith only [hga]) (hbound a).2
        (hbound a).1 (Nat.cast_nonneg K)
  · calc
      _ ≤ ((b : ℝ) - n) * f b := by nlinarith only [hhi]
      _ ≤ (K : ℝ) * C := mul_le_mul (by linarith only [hgb]) (hbound b).2
        (hbound b).1 (Nat.cast_nonneg K)

/-- The progression step is fixed only after the requested accuracy is chosen. -/
theorem tendsto_iff_eventually_on_multiples {f : ℕ → ℝ} {C L : ℝ}
    (hbound : ∀ i, 0 ≤ f i ∧ f i ≤ C) (hmono : Monotone (fun i : ℕ => (i : ℝ) * f i)) :
    Tendsto f atTop (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, |f (m*k) - L| < ε := by
  constructor
  · intro h ε he
    exact ⟨1, by decide, by simpa only [Nat.mul_one, Real.dist_eq] using
      (Metric.tendsto_nhds.1 h ε he)⟩
  · intro h
    apply Metric.tendsto_atTop.2
    intro ε he
    have he₂ : 0 < ε / 2 := by linarith
    obtain ⟨k, hk, hm⟩ := h (ε/2) he₂
    obtain ⟨M, hM⟩ := eventually_atTop.1 hm
    obtain ⟨T, hT⟩ := exists_nat_gt ((k : ℝ) * C / (ε/2))
    refine ⟨max (M*k) (T+1), ?_⟩
    intro n hn
    have hindex : M ≤ n/k := (Nat.le_div_iff_mul_le hk).2 ((le_max_left ..).trans hn)
    have hTn : T+1 ≤ n := (le_max_right ..).trans hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsmall : (k : ℝ) * C < (n : ℝ) * (ε/2) :=
      (div_lt_iff₀ he₂).1 (hT.trans_le (Nat.cast_le.mpr (by omega)))
    let a := (n/k)*k
    let b := (n/k+1)*k
    have han : a ≤ n := Nat.div_mul_le_self n k
    have hnb : n ≤ b := by simpa [b, Nat.mul_comm k] using (Nat.lt_mul_div_succ n hk).le
    have hab : b = a+k := Nat.add_one_mul ..
    obtain ⟨hlo, hhi⟩ := weighted_bracket hbound hmono han hnb (K := k)
      (by omega) (by omega)
    have hlo' : f a - f n < ε/2 := (mul_lt_mul_iff_right₀ hnpos).1 (hlo.trans_lt hsmall)
    have hhi' : f n - f b < ε/2 := (mul_lt_mul_iff_right₀ hnpos).1 (hhi.trans_lt hsmall)
    have ha : |f a - L| < ε/2 := hM _ hindex
    have hb : |f b - L| < ε/2 := hM _ (Nat.le_succ_of_le hindex)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [(abs_lt.1 ha).1, hlo'], by linarith only [(abs_lt.1 hb).2, hhi']⟩

theorem ramseyRate_iff_multiples (L : ℝ) :
    Tendsto ramseyRate atTop (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, |ramseyRate (m*k) - L| < ε :=
  tendsto_iff_eventually_on_multiples
    (fun i => ⟨ramseyRate_nonneg i, ramseyRate_le_log_four i⟩) ramseyRate_weighted_monotone

theorem ramseyRoot_iff_multiples (L : ℝ) :
    Tendsto (fun n : ℕ => (SimpleGraph.diagonalRamsey n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp L)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, |ramseyRate (m*k) - L| < ε :=
  (tendsto_ramseyRoot_iff_rate L).trans (ramseyRate_iff_multiples L)

#print axioms weighted_bracket
#print axioms tendsto_iff_eventually_on_multiples
#print axioms ramseyRate_iff_multiples
#print axioms ramseyRoot_iff_multiples

end Erdos77.MultiplierEnvelope
