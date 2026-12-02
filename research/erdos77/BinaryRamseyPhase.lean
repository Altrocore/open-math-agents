import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Binary doubling orbits confined to the phase interval. -/

namespace Erdos77.BinaryRamseyPhase

/-- The digit at `n` describes the transition from `x n` to `x (n+1)`. -/
structure Orbit (x d : ℕ → ℝ) : Prop where
  step : ∀ n, x (n + 1) = 2 * x n - d n
  digit : ∀ n, d n = 0 ∨ d n = 1
  lower : ∀ n, 13 / 30 < x n
  upper : ∀ n, x n ≤ 463 / 480

variable {x d : ℕ → ℝ}

/-- The upper bound `1 - 13/330` from the adjacent-ratio estimate lies inside
the phase interval. The endpoint `463/480` itself still rules out four ones. -/
theorem orbit_of_ratio_bound (hstep : ∀ n, x (n+1) = 2 * x n - d n)
    (hdigit : ∀ n, d n = 0 ∨ d n = 1) (hlo : ∀ n, 13 / 30 < x n)
    (hhi : ∀ n, x n ≤ 1 - 13 / 330) : Orbit x d :=
  ⟨hstep, hdigit, hlo, fun n => by linarith only [hhi n]⟩

private theorem no_four_ones (H : Orbit x d) (n : ℕ)
    (h₀ : d n = 1) (h₁ : d (n+1) = 1) (h₂ : d (n+2) = 1) : d (n+3) = 0 := by
  rcases H.digit (n+3) with h | h
  · exact h
  · exfalso
    linarith only [H.upper n, H.lower (n+4), H.step n, H.step (n+1),
      H.step (n+2), H.step (n+3), h₀, h₁, h₂, h]

private theorem first_two_ones (H : Orbit x d) (n : ℕ) (h₀ : d n = 0) :
    d (n+1) = 1 ∧ d (n+2) = 1 := by
  have h₁ : d (n+1) = 1 := (H.digit (n+1)).resolve_left fun hz => by
    linarith only [H.lower n, H.step n, H.step (n+1), H.upper (n+2), h₀, hz]
  refine ⟨h₁, (H.digit (n+2)).resolve_left fun hz => ?_⟩
  linarith only [H.lower n, H.step n, H.step (n+1), H.step (n+2), H.upper (n+3), h₀, h₁, hz]

private theorem four_step (H : Orbit x d) (n : ℕ) (h₀ : d n = 0)
    (h₁ : d (n+1) = 1) (h₂ : d (n+2) = 1) (h₃ : d (n+3) = 1) :
    d (n+4) = 0 ∧ x (n+4) = 16 * x n - 7 := by
  refine ⟨no_four_ones H (n+1) h₁ h₂ h₃, ?_⟩
  linarith only [H.step n, H.step (n+1), H.step (n+2), H.step (n+3), h₀, h₁, h₂, h₃]

/-- A positive displacement which expands by a factor of sixteen every four steps
cannot stay bounded. The recurrence only needs to hold at marked positive states. -/
private theorem no_positive_drift {P : ℕ → Prop} {y : ℕ → ℝ}
    (hb : ∀ i, y i ≤ 1)
    (hs : ∀ i, P i → 0 < y i → P (i+4) ∧ 16 * y i ≤ y (i+4))
    {n : ℕ} (hn : P n) : y n ≤ 0 := by
  apply le_of_not_gt
  intro hy
  have grow (j : ℕ) : P (n+4*j) ∧ ((j : ℝ) + 1) * y n ≤ y (n+4*j) := by
    induction j with
    | zero => simpa using And.intro hn (le_refl (y n))
    | succ j ih =>
      have hj : 0 ≤ (j : ℝ) * y n := mul_nonneg (Nat.cast_nonneg j) hy.le
      have hpos : 0 < y (n+4*j) := by nlinarith only [hy, ih.2, hj]
      obtain ⟨hp, hmul⟩ := hs (n+4*j) ih.1 hpos
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
      exact ⟨hp, by nlinarith only [hmul, ih.2, hj, hy]⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / y n)
  have hj' := (div_lt_iff₀ hy).mp hj
  nlinarith only [hj', (grow j).2, hb (n+4*j), hy]

private theorem zero_upper (H : Orbit x d) (n : ℕ) (h₀ : d n = 0) : x n ≤ 7 / 15 := by
  have h := no_positive_drift (P := fun i => d i = 0) (y := fun i => x i - 7/15)
    (fun i => by linarith only [H.upper i]) (by
      intro i hz hx
      obtain ⟨h₁, h₂⟩ := first_two_ones H i hz
      have h₃ : d (i+3) = 1 := (H.digit (i+3)).resolve_left fun hd => by
        linarith only [hx, H.step i, H.step (i+1), H.step (i+2), H.step (i+3),
          H.upper (i+4), hz, h₁, h₂, hd]
      obtain ⟨hnext, hval⟩ := four_step H i hz h₁ h₂ h₃
      exact ⟨hnext, by linarith only [hval]⟩) h₀
  linarith

/-- Each zero begins `01110`, including the zero of the next block. -/
theorem zero_followed_by_1110 (H : Orbit x d) (n : ℕ) (h₀ : d n = 0) :
    d (n+1) = 1 ∧ d (n+2) = 1 ∧ d (n+3) = 1 ∧ d (n+4) = 0 := by
  obtain ⟨h₁, h₂⟩ := first_two_ones H n h₀
  have h₃ : d (n+3) = 1 := (H.digit (n+3)).resolve_left fun hz => by
    linarith only [H.lower n, H.step n, H.step (n+1), H.step (n+2), h₀, h₁, h₂,
      zero_upper H (n+3) hz]
  exact ⟨h₁, h₂, h₃, (four_step H n h₀ h₁ h₂ h₃).1⟩

/-- Every zero digit has precisely the same real phase. -/
theorem zero_value (H : Orbit x d) (n : ℕ) (h₀ : d n = 0) : x n = 7 / 15 := by
  apply le_antisymm (zero_upper H n h₀)
  have h := no_positive_drift (P := fun i => d i = 0) (y := fun i => 7/15 - x i)
    (fun i => by linarith only [H.lower i]) (by
      intro i hz _
      obtain ⟨h₁, h₂, h₃, _⟩ := zero_followed_by_1110 H i hz
      obtain ⟨hnext, hval⟩ := four_step H i hz h₁ h₂ h₃
      exact ⟨hnext, by linarith only [hval]⟩) h₀
  linarith

/-- The only possible states are the four rotations of the repeating word `0111`. -/
theorem four_phases (H : Orbit x d) (n : ℕ) :
    x n = 7/15 ∨ x n = 14/15 ∨ x n = 13/15 ∨ x n = 11/15 := by
  rcases H.digit n with hz | h₀
  · exact Or.inl (zero_value H n hz)
  rcases H.digit (n+1) with hz | h₁
  · exact Or.inr (Or.inr (Or.inr (by linarith only [zero_value H (n+1) hz, H.step n, h₀])))
  rcases H.digit (n+2) with hz | h₂
  · exact Or.inr (Or.inr (Or.inl (by
      linarith only [zero_value H (n+2) hz, H.step n, H.step (n+1), h₀, h₁])))
  have hz := no_four_ones H n h₀ h₁ h₂
  exact Or.inr (Or.inl (by
    linarith only [zero_value H (n+3) hz, H.step n, H.step (n+1), H.step (n+2), h₀, h₁, h₂]))

#print axioms orbit_of_ratio_bound
#print axioms zero_followed_by_1110
#print axioms zero_value
#print axioms four_phases

end Erdos77.BinaryRamseyPhase
