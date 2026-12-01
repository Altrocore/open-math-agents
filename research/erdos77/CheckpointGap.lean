import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! Extending a forward Ramsey bound to the next checkpoint. The input
sequence is the order itself. The two exponential estimates are hypotheses. -/

open Filter
open scoped Topology

namespace Erdos77.CheckpointGap

/-- Monotonicity carries the later endpoint bound back to every index beyond
the forward window, provided the spacing and exponent satisfy the stated product bound. -/
theorem extend_cap {N : ℕ → ℝ} (hN : Monotone N) {m n d : ℕ} {a ℓ L : ℝ}
    (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hgap : (n : ℝ) ≤ L * m)
    (hcompatible : L * ℓ ≤ d * a)
    (hforward : ∀ h, m ≤ h → h ≤ d * m → N h ≤ Real.exp (a * h))
    (hend : N n ≤ Real.exp (ℓ * n)) :
    ∀ h, m ≤ h → h ≤ n → N h ≤ Real.exp (a * h) := by
  intro h hmh hhn
  by_cases hshort : h ≤ d * m
  · exact hforward h hmh hshort
  have hfar : (d : ℝ) * m ≤ h := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hshort))
  apply (hN hhn).trans (hend.trans (Real.exp_le_exp.mpr ?_))
  calc
    ℓ * n ≤ ℓ * (L * m) := mul_le_mul_of_nonneg_left hgap hℓ
    _ = (L * ℓ) * m := by ring
    _ ≤ (d * a) * m := mul_le_mul_of_nonneg_right hcompatible (Nat.cast_nonneg m)
    _ = a * (d * m) := by ring
    _ ≤ a * h := mul_le_mul_of_nonneg_left hfar ha

/-- Each of the three asymptotic inputs allows arbitrary positive slack.
Even equality in the limiting product condition suffices when the conclusion
also allows arbitrary slack. The checkpoint pairs may overlap or have gaps. -/
theorem eventually_extend_cap {N : ℕ → ℝ} (hN : Monotone N) {m n : ℕ → ℕ}
    {d : ℕ} (hd : 0 < d) {a ℓ L : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (hcompatible : L * ℓ ≤ (d : ℝ) * a)
    (hgap : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, (n i : ℝ) ≤ (L + ε) * m i)
    (hforward : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ h, m i ≤ h → h ≤ d * m i → N h ≤ Real.exp ((a + ε) * h))
    (hend : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, N (n i) ≤ Real.exp ((ℓ + ε) * n i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ h, m i ≤ h → h ≤ n i → N h ≤ Real.exp ((a + ε) * h) := by
  intro ε hε
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hlt : L * ℓ < (d : ℝ) * (a + ε) := by
    exact lt_of_le_of_lt hcompatible (mul_lt_mul_of_pos_left (by linarith) hdR)
  have hc : Continuous (fun x : ℝ => (L + x) * (ℓ + x)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ => (L + x) * (ℓ + x)) (𝓝 0) (𝓝 (L * ℓ)) := by
    simpa using (hc.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const hlt)
  have hδ : 0 < r / 2 := by positivity
  have hfit : (L + r / 2) * (ℓ + r / 2) < (d : ℝ) * (a + ε) := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith
  filter_upwards [hgap _ hδ, hforward _ hε, hend _ hδ] with i hi hf he
  exact extend_cap hN (by linarith) (by linarith) hi hfit.le hf he

/-- Without a spacing restriction, the larger of the two limiting exponents
bounds the entire interval between checkpoints. -/
theorem eventually_max_cap {N : ℕ → ℝ} (hN : Monotone N) {m n : ℕ → ℕ}
    {d : ℕ} (hd : 0 < d) {a ℓ L : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (hgap : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, (n i : ℝ) ≤ (L + ε) * m i)
    (hforward : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ h, m i ≤ h → h ≤ d * m i → N h ≤ Real.exp ((a + ε) * h))
    (hend : ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop, N (n i) ≤ Real.exp ((ℓ + ε) * n i)) :
    ∀ ε > (0 : ℝ), ∀ᶠ i : ℕ in atTop,
      ∀ h, m i ≤ h → h ≤ n i →
        N h ≤ Real.exp ((max a (L * ℓ / d) + ε) * h) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hprod : L * ℓ ≤ (d : ℝ) * max a (L * ℓ / d) := by
    rw [mul_comm (d : ℝ)]
    exact (div_le_iff₀ hdR).mp (le_max_right _ _)
  apply eventually_extend_cap hN hd (ha.trans (le_max_left _ _)) hℓ hprod hgap _ hend
  intro ε hε
  filter_upwards [hforward ε hε] with i hi h hm hh
  exact (hi h hm hh).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left _ _) _) (Nat.cast_nonneg h)))

/-- The two ratio thresholds used in the fivefold and thousandfold applications. -/
theorem checkpoint_constants :
    (17.9 : ℝ) * (Real.log 2 / 2) < 5 * 1.24344918 ∧
    (3598 : ℝ) * (Real.log 2 / 2) < 1000 * 1.24721613 := by
  constructor <;> linarith only [Real.log_two_lt_d9]

#print axioms extend_cap
#print axioms eventually_extend_cap
#print axioms eventually_max_cap
#print axioms checkpoint_constants

namespace Plateau

/-- The normalized dependent-random-choice expression stays below the
quadratic branch up to one and below the constant branch afterwards. -/
theorem drc_comparison {z : ℝ} (hz : 0 ≤ z) :
    min 1 (2 * z) * (2 - min z 1) ≤
      if z ≤ 1 then 1 + 2 * z - z ^ 2 else 2 := by
  by_cases h : z ≤ 1
  · rw [if_pos h, min_eq_left h]
    by_cases hhalf : 2 * z ≤ 1
    · rw [min_eq_right hhalf]
      nlinarith [sq_nonneg (1 - z)]
    · rw [min_eq_left (le_of_not_ge hhalf)]
      nlinarith [mul_nonneg hz (sub_nonneg.mpr h)]
  · rw [if_neg h, min_eq_right (le_of_not_ge h), min_eq_left (show 1 ≤ 2 * z by linarith)]
    norm_num

/-- The peak of the dyadic rate occurs at the switch between its two branches. -/
theorem dyadic_rate_le {x : ℝ} (hx : 1 ≤ x) :
    min 2 (1 + 4 * (x - 1)) / x ≤ 8 / 5 := by
  apply (div_le_iff₀ (show 0 < x by linarith)).mpr
  by_cases h : x ≤ 5 / 4
  · rw [min_eq_right (show 1 + 4 * (x - 1) ≤ 2 by linarith)]
    linarith
  · rw [min_eq_left (show 2 ≤ 1 + 4 * (x - 1) by linarith)]
    linarith

theorem dyadic_rate_eq_iff {x : ℝ} (hx : 1 ≤ x) :
    min 2 (1 + 4 * (x - 1)) / x = 8 / 5 ↔ x = 5 / 4 := by
  constructor
  · intro heq
    have he := (div_eq_iff (show x ≠ 0 by linarith)).mp heq
    by_cases h : x ≤ 5 / 4
    · rw [min_eq_right (show 1 + 4 * (x - 1) ≤ 2 by linarith)] at he
      linarith
    · rw [min_eq_left (show 2 ≤ 1 + 4 * (x - 1) by linarith)] at he
      linarith
  · rintro rfl
    norm_num

/-- On the diagonal the two-variable extension recovers the profile at every
point covered by its upper linear bound. -/
theorem extension_on_diagonal {g : ℝ → ℝ} {x ℓ : ℝ} (hg : g x ≤ 2 * ℓ * x) :
    min (2 * ℓ * min x x) (g ((x + x) / 2)) = g x := by
  rw [min_self, show (x + x) / 2 = x by ring, min_eq_right hg]

#print axioms drc_comparison
#print axioms dyadic_rate_le
#print axioms dyadic_rate_eq_iff
#print axioms extension_on_diagonal

end Plateau
end Erdos77.CheckpointGap
