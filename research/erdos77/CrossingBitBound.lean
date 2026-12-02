import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The degree-weight calculation for mixed bits in a bipartite incidence graph.
Here `t` counts occupied cells, and each four-cycle has four incident vertices. -/

open scoped BigOperators

namespace Erdos77.CrossingBitBound

noncomputable def weight (t d : ℝ) : ℝ := (t - 2 * d) / (2 * (t - d))

theorem local_charge {t d : ℝ} (ht : 0 < t) (hd : d ≤ t / 2) :
    weight t d * ((d - 1) * (t - d) / 2) = (d - 1) * (t - 2 * d) / 4 := by
  have hne : t - d ≠ 0 := by linarith
  unfold weight
  field_simp
  ring

private theorem scaled_weight {t d : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hhalf : d ≤ t / 2) :
    t / 2 - d ≤ t * weight t d := by
  have hden : 0 < 2 * (t - d) := by linarith
  rw [weight, ← mul_div_assoc, le_div_iff₀ hden]
  nlinarith [mul_nonneg hd (show 0 ≤ t - 2 * d by linarith)]

/-- A cycle has four vertices with total degree at most `t + 4`. -/
theorem cycle_weight {V : Type*} (Z : Finset V) (d : V → ℝ) {t : ℝ}
    (ht : 0 < t) (hfour : Z.card = 4)
    (hdegree : ∀ z ∈ Z, 0 ≤ d z ∧ d z ≤ t / 2)
    (hsum : ∑ z ∈ Z, d z ≤ t + 4) :
    1 - 4 / t ≤ ∑ z ∈ Z, weight t (d z) := by
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    t * (1 - 4 / t) = t - 4 := by field_simp
    _ ≤ ∑ z ∈ Z, (t / 2 - d z) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, hfour, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    _ ≤ ∑ z ∈ Z, t * weight t (d z) := Finset.sum_le_sum fun z hz =>
      scaled_weight ht (hdegree z hz).1 (hdegree z hz).2
    _ = t * ∑ z ∈ Z, weight t (d z) := (Finset.mul_sum ..).symm

/-- Sum the charged cycle counts over the support of the degrees. -/
theorem total_charge {V : Type*} (Z : Finset V) (d count : V → ℝ) {t : ℝ}
    (ht : 0 < t) (hhalf : ∀ z ∈ Z, d z ≤ t / 2)
    (hdegree : ∑ z ∈ Z, d z = 2 * t)
    (hcount : ∀ z ∈ Z, count z ≤ (d z - 1) * (t - d z) / 2) :
    ∑ z ∈ Z, weight t (d z) * count z ≤
      t * (2 * t - Z.card) / 4 - ∑ z ∈ Z, d z * (d z - 1) / 2 := by
  have hlocal (z : V) (hz : z ∈ Z) :
      weight t (d z) * count z ≤ t / 4 * (d z - 1) - d z * (d z - 1) / 2 := by
    have hnonneg : 0 ≤ weight t (d z) := by
      have hd := hhalf z hz
      unfold weight
      apply div_nonneg <;> linarith
    calc
      _ ≤ weight t (d z) * ((d z - 1) * (t - d z) / 2) :=
        mul_le_mul_of_nonneg_left (hcount z hz) hnonneg
      _ = _ := by rw [local_charge ht (hhalf z hz)]; ring
  calc
    _ ≤ ∑ z ∈ Z, (t / 4 * (d z - 1) - d z * (d z - 1) / 2) :=
      Finset.sum_le_sum hlocal
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hdegree]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      ring

/-- Counting each four-cycle's two opposite pairs gives the cycle bound used below. -/
theorem four_cycles_le {t C : ℝ} (ht : 0 ≤ t) (hpairs : 2 * C ≤ t * (t - 1) / 2) :
    4 * C ≤ t ^ 2 := by nlinarith

/-- The exact bit count and the two incidence estimates yield the required
lower bound for four times the number of mixed bits. -/
theorem bit_lower_bound {t v W C q : ℝ} (ht : 0 < t)
    (hbits : q = t * (t - 1) / 2 - W - C) (hcycles : 4 * C ≤ t ^ 2)
    (hweighted : (1 - 4 / t) * C ≤ t * (2 * t - v) / 4 - W) :
    t * v - 6 * t ≤ 4 * q := by
  have hcorrection : (4 / t) * C ≤ t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    nlinarith
  nlinarith

/-- A degree at most a quarter of the number of occupied cells contributes
at least one third of a unit of cycle weight. -/
theorem light_weight {t d : ℝ} (ht : 0 < t) (_hd : 0 ≤ d) (hlight : d ≤ t / 4) :
    1 / 3 ≤ weight t d := by
  have hden : 0 < 2 * (t - d) := by linarith
  rw [weight, le_div_iff₀ hden]
  linarith

/-- When all four degrees are light, the incident cycle weight is at least `4/3`. -/
theorem light_cycle_weight {V : Type*} (Z : Finset V) (d : V → ℝ) {t : ℝ}
    (ht : 0 < t) (hfour : Z.card = 4)
    (hlight : ∀ z ∈ Z, 0 ≤ d z ∧ d z ≤ t / 4) :
    4 / 3 ≤ ∑ z ∈ Z, weight t (d z) := by
  calc
    4 / 3 = ∑ _z ∈ Z, (1 / 3 : ℝ) := by
      simp only [Finset.sum_const, hfour, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := Finset.sum_le_sum fun z hz => light_weight ht (hlight z hz).1 (hlight z hz).2

/-- Combining the weighted cycle and wedge estimates gives the sharp deletion coefficient. -/
theorem light_wedge_cycle_bound {t J W C : ℝ}
    (hweighted : (4 / 3) * C ≤ t * J / 4 - W) (hwedge : W ≤ t * J / 8) :
    32 * (W + C) ≤ 7 * (t * J) := by
  linarith

#print axioms local_charge
#print axioms cycle_weight
#print axioms total_charge
#print axioms four_cycles_le
#print axioms bit_lower_bound
#print axioms light_weight
#print axioms light_cycle_weight
#print axioms light_wedge_cycle_bound

end Erdos77.CrossingBitBound
