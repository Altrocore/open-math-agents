import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic

/-! Laplace-transform comparison for arbitrary finite families of signed bit patterns. -/

namespace Erdos77.PatternAlignment

open scoped BigOperators

variable {α ι : Type*}

/-- A coordinate with value `none` places no restriction on the assignment. -/
def Matches (p : α → Option Bool) (x : α → Bool) : Prop :=
  ∀ j, p j = none ∨ p j = some (x j)

noncomputable def indicator (p : α → Option Bool) (x : α → Bool) : ℕ := by
  classical
  exact if Matches p x then 1 else 0

/-- Indexing by a finite type allows repeated patterns with distinct indices. -/
noncomputable def count [Fintype ι] (P : ι → α → Option Bool) (x : α → Bool) : ℕ :=
  ∑ i, indicator (P i) x

/-- Preserve the support of each pattern and request `true` at every specified bit. -/
def aligned (P : ι → α → Option Bool) (i : ι) (j : α) : Option Bool :=
  (P i j).map (fun _ => true)

private def alignAt [DecidableEq α] (j : α) (p : α → Option Bool) : α → Option Bool :=
  Function.update p j ((p j).map (fun _ => true))

private def rest (p : α → Option Bool) (x : α → Bool) (j : α) : Prop :=
  ∀ h, h ≠ j → p h = none ∨ p h = some (x h)

private theorem matches_update [DecidableEq α] (p : α → Option Bool) (x : α → Bool)
    (j : α) (v : Bool) :
    Matches p (Function.update x j v) ↔ rest p x j ∧ (p j = none ∨ p j = some v) := by
  constructor
  · intro h
    exact ⟨fun a ha => by simpa [Function.update_of_ne ha] using h a,
      by simpa using h j⟩
  · rintro ⟨h, h'⟩ a
    by_cases e : a = j
    · subst a
      simpa using h'
    · simpa [Function.update_of_ne e] using h a e

private theorem aligned_rest [DecidableEq α] (p : α → Option Bool) (x : α → Bool) (j : α) :
    rest (alignAt j p) x j ↔ rest p x j := by
  constructor <;> intro h a ha <;>
    simpa [alignAt, Function.update_of_ne ha] using h a ha

private theorem indicator_pair [DecidableEq α] (p : α → Option Bool) (x : α → Bool) (j : α) :
    let before := fun b => indicator p (Function.update x j b)
    let after := fun b => indicator (alignAt j p) (Function.update x j b)
    before false + before true = after false + after true ∧
    after false ≤ before false ∧ after false ≤ before true := by
  classical
  dsimp only
  simp only [indicator, matches_update, aligned_rest]
  simp only [alignAt, Function.update_self]
  by_cases h : rest p x j
  · cases e : p j with
    | none => simp [h]
    | some b => cases b <;> simp [h]
  · simp [h]

private theorem two_powers {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    {a b c d : ℕ} (sum : a + b = c + d) (hca : c ≤ a) (hcb : c ≤ b) :
    z ^ a + z ^ b ≤ z ^ c + z ^ d := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hca
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hcb
  have hd : d = c + u + v := by omega
  have hu : z ^ u ≤ 1 := pow_le_one₀ hz hz'
  have hv : z ^ v ≤ 1 := pow_le_one₀ hz hz'
  have h := mul_nonneg (pow_nonneg hz c) (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
  rw [hd]
  simp only [pow_add]
  nlinarith only [h]

private theorem pair_bound [Fintype ι] [DecidableEq α] (P : ι → α → Option Bool)
    (x : α → Bool) (j : α) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let before := fun b => z ^ count P (Function.update x j b)
    let after := fun b => z ^ count (fun i => alignAt j (P i)) (Function.update x j b)
    before false + before true ≤ after false + after true := by
  apply two_powers hz hz'
  · simp only [count, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (indicator_pair (P i) x j).1)
  · exact Finset.sum_le_sum (fun i _ => (indicator_pair (P i) x j).2.1)
  · exact Finset.sum_le_sum (fun i _ => (indicator_pair (P i) x j).2.2)

private def flip [DecidableEq α] (j : α) (x : α → Bool) : α → Bool :=
  Function.update x j (!(x j))

private theorem flip_involutive [DecidableEq α] (j : α) : Function.Involutive (flip j) := by
  intro x
  simp [flip, Function.update_eq_self]

private theorem sum_pairs [Fintype α] [DecidableEq α] (j : α) (f : (α → Bool) → ℝ) :
    (∑ x, (f (Function.update x j false) + f (Function.update x j true)))
      = (∑ x, f x) + (∑ x, f x) := by
  classical
  calc
    _ = ∑ x, (f x + f (flip j x)) := by
      apply Finset.sum_congr rfl
      intro x _
      cases h : x j
      · have eqn : Function.update x j false = x :=
          (Function.update_eq_self_iff).2 h.symm
        simp [flip, h, eqn]
      · have eqn : Function.update x j true = x :=
          (Function.update_eq_self_iff).2 h.symm
        simp [flip, h, eqn, add_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, (flip_involutive j).bijective.sum_comp f]

private theorem align_at_le [Fintype ι] [Fintype α] [DecidableEq α]
    (P : ι → α → Option Bool) (j : α) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ x, z ^ count P x) ≤ ∑ x, z ^ count (fun i => alignAt j (P i)) x := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (α → Bool)))
    (fun x _ => pair_bound P x j hz hz')
  dsimp only at h
  rw [sum_pairs j (fun x => z ^ count P x),
      sum_pairs j (fun x => z ^ count (fun i => alignAt j (P i)) x)] at h
  linarith

private def alignOn [DecidableEq α] (s : Finset α) (P : ι → α → Option Bool)
    (i : ι) (j : α) : Option Bool :=
  if j ∈ s then aligned P i j else P i j

/-- Summing over all fair bit assignments, changing every specified entry in every pattern
to `true` increases the generating function on the entire closed interval [0,1]. -/
theorem sum_pow_count_le_aligned [Fintype α] [DecidableEq α] [Fintype ι] (P : ι → α → Option Bool)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ x : α → Bool, z ^ count P x) ≤ ∑ x : α → Bool, z ^ count (aligned P) x := by
  classical
  have allSets (s : Finset α) :
      (∑ x, z ^ count P x) ≤ ∑ x, z ^ count (alignOn s P) x := by
    induction s using Finset.induction_on with
    | empty =>
      have h : alignOn (∅ : Finset α) P = P := by funext i j; simp [alignOn]
      rw [h]
    | insert a s ha ih =>
      have h : (fun i => alignAt a (alignOn s P i)) = alignOn (insert a s) P := by
        funext i j
        by_cases hj : j = a
        · subst j
          simp [alignAt, alignOn, aligned, ha]
        · simp [alignAt, alignOn, hj]
      exact ih.trans (h ▸ align_at_le (alignOn s P) a hz hz')
  have h : alignOn (Finset.univ : Finset α) P = aligned P := by
    funext i j
    simp [alignOn]
  simpa only [h] using allSets Finset.univ

#print axioms sum_pow_count_le_aligned

end Erdos77.PatternAlignment
