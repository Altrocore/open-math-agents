import SmoothBrackets
import RamseyTarget

/-! A two-scale convergence criterion for normalized logarithmic growth. -/

open Filter
open scoped Topology

namespace RamseyGrowth

/-- Eventual one-sided control of the drop when the argument triples. -/
def Tripling (u : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n ≥ N, u n ≤ u (3 * n) + δ

private theorem iterate_tripling {u : ℕ → ℝ} {δ : ℝ} {N : ℕ}
    (step : ∀ n ≥ N, u n ≤ u (3 * n) + δ) (x : ℕ) (hx : N ≤ x) (j : ℕ) :
    u x ≤ u (3^j * x) + (j : ℝ) * δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx' : x ≤ 3^j * x := Nat.le_mul_of_pos_left x (by positivity)
    have hs := step (3^j * x) (hx.trans hx')
    rw [pow_succ', Nat.mul_assoc, Nat.cast_succ]
    linarith

/-- A multiplicative bracket controls the additive error in normalized logarithms. -/
private theorem compare_nearby {u : ℕ → ℝ} {B ρ : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hB : ∀ n, u n ≤ B)
    (hm : Monotone (fun n : ℕ => (n : ℝ) * u n)) (hρ : 1 < ρ)
    {m n : ℕ} (hpos : 0 < m) (hmn : m ≤ n) (hgap : (n : ℝ) ≤ ρ * (m : ℝ)) :
    u m ≤ u n + B * (ρ - 1) := by
  have h := (hm hmn).trans (mul_le_mul_of_nonneg_right hgap (h0 n))
  change (m : ℝ) * u m ≤ ρ * (m : ℝ) * u n at h
  rw [mul_comm ρ (m : ℝ), mul_assoc] at h
  have h' : u m ≤ ρ * u n := le_of_mul_le_mul_left h (by exact_mod_cast hpos)
  have h'' := mul_le_mul_of_nonneg_right (hB n) (sub_nonneg.mpr hρ.le)
  linarith

/-- Monotonicity of the unnormalized sequence and two scale conditions imply convergence.
The separate arithmetic lemma supplies uniform brackets by powers of two and three. -/
theorem tendsto_of_brackets (bracket : SmoothBrackets) {u : ℕ → ℝ} {L B : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hB : ∀ n, u n ≤ B)
    (hm : Monotone (fun n : ℕ => (n : ℝ) * u n))
    (hdy : Tendsto (fun t : ℕ => u (2^t)) atTop (𝓝 L)) (htr : Tripling u) :
    Tendsto u atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hB0 : 0 ≤ B := (h0 1).trans (hB 1)
  let q := ε / (4 * (B + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hρ : 1 < 1 + q := by linarith
  have hgap : B * ((1 + q) - 1) ≤ ε / 4 := by
    have eq : q * (4 * (B + 1)) = ε := by
      dsimp [q]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨J, grid⟩ := bracket (1 + q) hρ
  let δ := ε / (4 * ((J : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hjδ : ∀ j : ℕ, j ≤ J → (j : ℝ) * δ ≤ ε/4 := by
    intro j hj
    have eq : δ * (4 * ((J : ℝ) + 1)) = ε := by
      dsimp [δ]
      exact div_mul_cancel₀ _ (by positivity)
    have hj' : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hj
    have hle := mul_le_mul_of_nonneg_right hj' hδ.le
    nlinarith
  obtain ⟨K, hK⟩ := htr δ hδ
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hdy (ε/4) (by positivity)
  obtain ⟨N, hN⟩ := grid (max T K)
  use max N (max K 1)
  intro n hn
  have hnN := (le_max_left N (max K 1)).trans hn
  have hnK := (le_max_left K 1).trans ((le_max_right N (max K 1)).trans hn)
  have hn1 := (le_max_right K 1).trans ((le_max_right N (max K 1)).trans hn)
  obtain ⟨⟨t, j, ht, hj, hp, hnear⟩, ⟨v, i, hv, hi, hp', hnear'⟩⟩ := hN n hnN
  have htK : K ≤ 2^t := ((le_max_right T K).trans ht).trans (Nat.lt_two_pow_self.le)
  have lower := compare_nearby h0 hB hm hρ (by positivity) hp hnear
  have upper := compare_nearby h0 hB hm hρ (Nat.mul_pos (by positivity) hn1) hp' hnear'
  have fromDyadic := iterate_tripling hK (2^t) htK j
  rw [Nat.mul_comm (3^j)] at fromDyadic
  have toDyadic := iterate_tripling hK n hnK i
  have ht' := hT t ((le_max_left T K).trans ht)
  have hv' := hT v ((le_max_left T K).trans hv)
  simp only [Real.dist_eq, abs_lt] at ht' hv' ⊢
  have hj' := hjδ j hj
  have hi' := hjδ i hi
  constructor <;> linarith

/-- The reverse implications are immediate for any convergent sequence. -/
theorem dyadic_tripling_of_tendsto {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun t : ℕ => u (2^t)) atTop (𝓝 L) ∧ Tripling u := by
  constructor
  · apply h.comp
    exact tendsto_atTop_mono (fun n : ℕ => (Nat.lt_two_pow_self : n < 2^n).le) tendsto_id
  · intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (δ/2) (by positivity)
    use N
    intro n hn
    have left := hN n hn
    have right := hN (3*n) (by omega)
    simp only [Real.dist_eq, abs_lt] at left right
    linarith

/-- A dyadic limit and eventual one-sided tripling are necessary and sufficient. -/
theorem tendsto_iff_dyadic_tripling {u : ℕ → ℝ} {L B : ℝ}
    (h0 : ∀ n, 0 ≤ u n) (hB : ∀ n, u n ≤ B)
    (hm : Monotone (fun n : ℕ => (n : ℝ) * u n)) :
    Tendsto u atTop (𝓝 L) ↔
    Tendsto (fun t : ℕ => u (2^t)) atTop (𝓝 L) ∧ Tripling u :=
  ⟨dyadic_tripling_of_tendsto, fun ⟨d, t⟩ => tendsto_of_brackets smoothBrackets h0 hB hm d t⟩

end RamseyGrowth

namespace Erdos77

/-- A characterization for the exact root sequence in the pinned Erdős 77 statement. -/
theorem ramseyRoot_iff_dyadic_tripling (L : ℝ) :
    Tendsto (fun n : ℕ => (SimpleGraph.diagonalRamsey n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (Real.exp L)) ↔
    Tendsto (fun t : ℕ => ramseyRate (2^t)) atTop (𝓝 L) ∧ RamseyGrowth.Tripling ramseyRate :=
  (tendsto_ramseyRoot_iff_rate L).trans
    (RamseyGrowth.tendsto_iff_dyadic_tripling ramseyRate_nonneg ramseyRate_le_log_four
      ramseyRate_weighted_monotone)

#print axioms ramseyRoot_iff_dyadic_tripling

end Erdos77
