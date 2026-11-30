import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An averaging inequality for the two orientations of a mixed neighbourhood. -/

open scoped BigOperators

namespace Erdos77.MixedAverage

theorem exists_mixed_ge {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (d : V → ℝ) (a : V → V → ℝ)
    (hd : ∀ x, 0 ≤ d x ∧ d x ≤ (Fintype.card V : ℝ) - 1)
    (hdiag : ∀ x, a x x = 0)
    (hskew : ∀ x y, a x y - a y x = d x - d y)
    (htotal : ∑ x, ∑ y, a x y = ∑ z, d z * ((Fintype.card V : ℝ) - 1 - d z)) :
    let n : ℝ := Fintype.card V
    let p := (∑ x, d x) / (n * (n - 1))
    ∃ x y, x ≠ y ∧ (n - 1) * p * (1 - p) ≤ a x y := by
  classical
  let n : ℝ := Fintype.card V
  let S := ∑ x, d x
  let Q := ∑ x, d x ^ 2
  let p := S / (n * (n - 1))
  let T := (n - 1) * p * (1 - p)
  change ∃ x y, x ≠ y ∧ T ≤ a x y
  have hn : 2 ≤ n := by
    dsimp [n]
    exact_mod_cast hV
  have hnpos : 0 < n := by linarith
  have hnp : n * (n - 1) ≠ 0 := mul_ne_zero hnpos.ne' (by linarith)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hp : p * (n * (n - 1)) = S := div_mul_cancel₀ S hnp
  change ∀ x, 0 ≤ d x ∧ d x ≤ n - 1 at hd
  by_contra! hnot
  -- On distinct pairs, the larger orientation absorbs the squared degree difference.
  let w (x y : V) := n * (a x y + a y x) + (d x - d y) ^ 2
  let u (x y : V) := 2 * n * T - (if x = y then 2 * n * T else 0)
  have strict (x y : V) (hne : x ≠ y) : w x y < u x y := by
    dsimp [w, u]
    rw [if_neg hne, sub_zero]
    have hscaled := congrArg (fun z : ℝ => n * z) (hskew x y)
    change n * (a x y - a y x) = n * (d x - d y) at hscaled
    rcases le_total (d x) (d y) with h | h
    · have hbound : 0 ≤ n - (d y - d x) := by linarith [(hd y).2, (hd x).1]
      have hsq := mul_nonneg (sub_nonneg.mpr h) hbound
      have horient := mul_lt_mul_of_pos_left (hnot y x hne.symm) (by linarith : 0 < 2*n)
      nlinarith
    · have hbound : 0 ≤ n - (d x - d y) := by linarith [(hd x).2, (hd y).1]
      have hsq := mul_nonneg (sub_nonneg.mpr h) hbound
      have horient := mul_lt_mul_of_pos_left (hnot x y hne) (by linarith : 0 < 2*n)
      nlinarith
  have hrow (x : V) : ∑ y, w x y < ∑ y, u x y := by
    apply Finset.sum_lt_sum
    · intro y _
      by_cases h : x = y
      · subst y
        simp [w, u, hdiag]
      · exact (strict x y h).le
    · obtain ⟨y, hy⟩ := exists_ne x
      exact ⟨y, Finset.mem_univ _, strict x y hy.symm⟩
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hrow x)
  have hsqsum : (∑ x, ∑ y, (d x - d y) ^ 2) = 2 * n * Q - 2 * S ^ 2 := by
    simp [n, Q, S, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, nsmul_eq_mul]
    ring
  have hamass : (∑ x, ∑ y, a x y) = (n - 1) * S - Q := by
    rw [htotal]
    change ∑ z, d z * (n - 1 - d z) = _
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S, Q, sq]
    ring
  have hflip : (∑ x, ∑ y, a y x) = ∑ x, ∑ y, a x y := Finset.sum_comm
  have hw : (∑ x, ∑ y, w x y) =
      n * ((∑ x, ∑ y, a x y) + ∑ x, ∑ y, a y x) + ∑ x, ∑ y, (d x - d y) ^ 2 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu : (∑ x, ∑ y, u x y) = n * (n * (2 * n * T) - 2 * n * T) := by
    simp [u, Finset.sum_sub_distrib, nsmul_eq_mul, n]
    ring
  rw [hw, hflip, hamass, hsqsum, hu] at hsum
  dsimp only [T] at hsum
  rw [← hp] at hsum
  nlinarith only [hsum]

end Erdos77.MixedAverage
