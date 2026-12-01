import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact double counting for paired thinning in a finite target set. -/

namespace Erdos77.PairedThinning

open scoped BigOperators Classical

variable {L R V : Type*}

/-- The targets retained by a left and a right root. -/
noncomputable def retained (red : L → V → Prop) (blue : R → V → Prop)
    (targets : Finset V) (left : L) (right : R) : Finset V :=
  targets.filter (fun v => red left v ∧ blue right v)

/-- The product of the two root degrees counts ordered root pairs at each target. -/
theorem double_count (red : L → V → Prop) (blue : R → V → Prop)
    (left : Finset L) (right : Finset R) (targets : Finset V) :
    (∑ p ∈ left ×ˢ right, (retained red blue targets p.1 p.2).card) =
      ∑ v ∈ targets, (left.filter (fun x => red x v)).card *
        (right.filter (fun y => blue y v)).card := by
  classical
  calc
    _ = ∑ p ∈ left ×ˢ right, ∑ v ∈ targets,
          if red p.1 v ∧ blue p.2 v then 1 else (0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.card_filter (fun v => red p.1 v ∧ blue p.2 v) targets
    _ = ∑ v ∈ targets, ∑ p ∈ left ×ˢ right,
          if red p.1 v ∧ blue p.2 v then 1 else (0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.card_filter, ← Finset.card_product]
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨hl, hr⟩, hred, hblue⟩ => ⟨⟨hl, hred⟩, hr, hblue⟩,
        fun ⟨⟨hl, hred⟩, hr, hblue⟩ => ⟨⟨hl, hr⟩, hred, hblue⟩⟩

/-- Some pair reaches the double-counting lower bound on the mean retention.
The multiplication form also handles an empty target set and a zero degree bound. -/
theorem exists_large_retained (red : L → V → Prop) (blue : R → V → Prop)
    (left : Finset L) (right : Finset R) (targets : Finset V) (d : ℕ)
    (left_nonempty : left.Nonempty) (right_nonempty : right.Nonempty)
    (degrees : ∀ v ∈ targets, d ≤ (left.filter (fun x => red x v)).card *
      (right.filter (fun y => blue y v)).card) :
    ∃ x ∈ left, ∃ y ∈ right,
      targets.card * d ≤ left.card * right.card * (retained red blue targets x y).card := by
  classical
  obtain ⟨x, hx⟩ := left_nonempty
  obtain ⟨y, hy⟩ := right_nonempty
  have nonempty : (left ×ˢ right).Nonempty :=
    ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (left ×ˢ right)
    (fun p => (retained red blue targets p.1 p.2).card) nonempty
  obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hp
  refine ⟨p.1, hleft, p.2, hright, ?_⟩
  calc
    targets.card * d = ∑ _v ∈ targets, d := by simp
    _ ≤ ∑ v ∈ targets, (left.filter (fun x => red x v)).card *
        (right.filter (fun y => blue y v)).card := Finset.sum_le_sum degrees
    _ = ∑ q ∈ left ×ˢ right, (retained red blue targets q.1 q.2).card :=
      (double_count red blue left right targets).symm
    _ ≤ ∑ _q ∈ left ×ˢ right, (retained red blue targets p.1 p.2).card :=
      Finset.sum_le_sum hmax
    _ = _ := by simp

/-- For a finite probability distribution and a variable valued in [0,1],
the mass of values at least the mean minus epsilon is at least epsilon/(1+epsilon).
The conclusion is in multiplication form. -/
theorem mass_near_mean (S : Finset V) (w value : V → ℝ) (ε : ℝ)
    (mass : ∑ v ∈ S, w v = 1)
    (weight_nonneg : ∀ v ∈ S, 0 ≤ w v)
    (value_range : ∀ v ∈ S, 0 ≤ value v ∧ value v ≤ 1) :
    let m := ∑ v ∈ S, w v * value v
    ε ≤ (1 + ε) * ∑ v ∈ S.filter (fun v => m - ε ≤ value v), w v := by
  classical
  let m := ∑ v ∈ S, w v * value v
  let good := ∑ v ∈ S.filter (fun v => m - ε ≤ value v), w v
  change ε ≤ (1 + ε) * good
  have hm : 0 ≤ m :=
    Finset.sum_nonneg fun v hv => mul_nonneg (weight_nonneg v hv) (value_range v hv).1
  have hg : 0 ≤ good :=
    Finset.sum_nonneg fun v hv => weight_nonneg v (Finset.mem_filter.mp hv).1
  have term :
      ∀ v ∈ S, w v * value v ≤ w v * (m - ε) +
        (if m - ε ≤ value v then w v else 0) * (1 - (m - ε)) := by
    intro v hv
    by_cases hv' : m - ε ≤ value v
    · simp only [if_pos hv']
      calc
        w v * value v ≤ w v * 1 :=
          mul_le_mul_of_nonneg_left (value_range v hv).2 (weight_nonneg v hv)
        _ = _ := by ring
    · simp only [if_neg hv', zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hv') (weight_nonneg v hv)
  have hmean : m ≤ (m - ε) + good * (1 - (m - ε)) := by
    calc
      m ≤ ∑ v ∈ S, (w v * (m - ε) +
          (if m - ε ≤ value v then w v else 0) * (1 - (m - ε))) :=
        Finset.sum_le_sum term
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, mass, one_mul]
        rw [← Finset.sum_filter]
  have hfirst : ε ≤ good * (1 - (m - ε)) := by linarith
  have hsecond : good * (1 - (m - ε)) ≤ good * (1 + ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hg
  simpa only [mul_comm good] using hfirst.trans hsecond

#print axioms double_count
#print axioms exists_large_retained
#print axioms mass_near_mean

end Erdos77.PairedThinning
