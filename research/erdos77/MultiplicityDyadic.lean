import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos77.Multiplicity

private theorem quadratic_bound (d x m h : ℝ) (hd : 0 ≤ d)
    (hlo : 2 * x ≤ 3 * m) (hhi : 3 * m ≤ 4 * x)
    (hm : d * (2 * x * m - m ^ 2) ≤ h) :
    8 * d * x ^ 2 ≤ 9 * h := by
  have prod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have bound : 8 * x ^ 2 ≤ 9 * (2 * x * m - m ^ 2) := by
    nlinarith only [prod]
  nlinarith only [mul_le_mul_of_nonneg_left bound hd, hm]

/-- Two consecutive dyadic samples retain at least 8/9 of the maximum of
the concave quadratic m ↦ d(2xm - m²) when they bracket x. -/
theorem dyadic_quadratic_transfer (d x a h : ℝ) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hax : a ≤ x) (hxa : x ≤ 2 * a)
    (hl : d * (2 * x * a - a ^ 2) ≤ h)
    (hr : d * (2 * x * (2 * a) - (2 * a) ^ 2) ≤ h) :
    8 * d * x ^ 2 ≤ 9 * h := by
  by_cases side : 2 * x ≤ 3 * a
  · exact quadratic_bound d x a h hd side (by linarith) hl
  · exact quadratic_bound d x (2 * a) h hd (by linarith) (by linarith) hr

end Erdos77.Multiplicity

#print axioms Erdos77.Multiplicity.dyadic_quadratic_transfer
