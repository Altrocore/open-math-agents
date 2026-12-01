import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Harris correlation for a finite independent Boolean sample, and its
application to shared-sample red and blue clique avoidance. -/

open scoped BigOperators Classical

namespace Erdos77.PanelCorrelation

/-- A sample contains exactly the coordinates whose bits are true.
The product order on Boolean samples is inclusion. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Expectation in the product law with probability `p` of a true bit. -/
def expectation (p : ℝ) : (n : ℕ) → (Cube n → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      (1 - p) * expectation p n (fun x => f (Fin.cons false x)) +
      p * expectation p n (fun x => f (Fin.cons true x))

private theorem cons_le {n : ℕ} {a b : Bool} (hab : a ≤ b) {x y : Cube n}
    (hxy : x ≤ y) : (Fin.cons a x : Cube (n + 1)) ≤ Fin.cons b y := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hab
  · simpa using hxy j

/-- Expectation under the Bernoulli product law preserves pointwise inequalities. -/
theorem expectation_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    {f g : Cube n → ℝ} (pointwise : ∀ x, f x ≤ g x) :
    expectation p n f ≤ expectation p n g := by
  induction n with
  | zero => exact pointwise Fin.elim0
  | succ n ih =>
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih (fun x => pointwise (Fin.cons false x))) (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left (ih (fun x => pointwise (Fin.cons true x))) hp0)

/-- Two decreasing functions on the Boolean cube are positively correlated
under the Bernoulli product law. -/
theorem harris_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    {f g : Cube n → ℝ} (hf : Antitone f) (hg : Antitone g) :
    expectation p n f * expectation p n g ≤
      expectation p n (fun x => f x * g x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let f₀ (x : Cube n) := f (Fin.cons false x)
      let f₁ (x : Cube n) := f (Fin.cons true x)
      let g₀ (x : Cube n) := g (Fin.cons false x)
      let g₁ (x : Cube n) := g (Fin.cons true x)
      have false_le_true : (false : Bool) ≤ true := by decide
      have hF : expectation p n f₁ ≤ expectation p n f₀ :=
        expectation_mono hp0 hp1 fun _ => hf (cons_le false_le_true le_rfl)
      have hG : expectation p n g₁ ≤ expectation p n g₀ :=
        expectation_mono hp0 hp1 fun _ => hg (cons_le false_le_true le_rfl)
      have h₀ := ih (f := f₀) (g := g₀)
        (fun _ _ h => hf (cons_le le_rfl h)) (fun _ _ h => hg (cons_le le_rfl h))
      have h₁ := ih (f := f₁) (g := g₁)
        (fun _ _ h => hf (cons_le le_rfl h)) (fun _ _ h => hg (cons_le le_rfl h))
      generalize ha : expectation p n f₀ = a at hF h₀
      generalize hb : expectation p n f₁ = b at hF h₁
      generalize hc : expectation p n g₀ = c at hG h₀
      generalize hd : expectation p n g₁ = d at hG h₁
      change ((1-p) * expectation p n f₀ + p * expectation p n f₁) *
          ((1-p) * expectation p n g₀ + p * expectation p n g₁) ≤
        (1-p) * expectation p n (fun x => f₀ x * g₀ x) +
          p * expectation p n (fun x => f₁ x * g₁ x)
      rw [ha, hb, hc, hd]
      calc
        _ ≤ (1-p) * (a*c) + p * (b*d) := by
          apply sub_nonneg.mp
          have eq :
              (1-p) * (a*c) + p * (b*d) -
                ((1-p)*a+p*b) * ((1-p)*c+p*d) =
              (p * (1-p)) * ((a-b) * (c-d)) := by ring
          rw [eq]
          exact mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1))
            (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp1))
          (mul_le_mul_of_nonneg_left h₁ hp0)

/-- The real-valued indicator of an event on a sample. -/
noncomputable def eventIndicator {n : ℕ} (A : Cube n → Prop) (x : Cube n) : ℝ :=
  if A x then 1 else 0

/-- The probability of an event in the Bernoulli product law. -/
noncomputable def probability (p : ℝ) {n : ℕ} (A : Cube n → Prop) : ℝ :=
  expectation p n (eventIndicator A)

private theorem eventIndicator_antitone {n : ℕ} {A : Cube n → Prop}
    (down : ∀ ⦃x y⦄, x ≤ y → A y → A x) : Antitone (eventIndicator A) := by
  intro x y h
  by_cases hy : A y
  · simp [eventIndicator, hy, down h hy]
  · by_cases hx : A x <;> simp [eventIndicator, hx, hy]

/-- The product of the probabilities of decreasing events is at most the
probability of any event containing their intersection in one shared sample. -/
theorem decreasing_event_product_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    {A B T : Cube n → Prop}
    (downA : ∀ ⦃x y⦄, x ≤ y → A y → A x)
    (downB : ∀ ⦃x y⦄, x ≤ y → B y → B x)
    (implies : ∀ x, A x → B x → T x) :
    probability p A * probability p B ≤ probability p T := by
  refine (harris_antitone hp0 hp1 (eventIndicator_antitone downA)
    (eventIndicator_antitone downB)).trans (expectation_mono hp0 hp1 ?_)
  intro x
  by_cases ha : A x
  · by_cases hb : B x
    · simp [eventIndicator, ha, hb, implies x ha hb]
    · by_cases ht : T x <;> simp [eventIndicator, ha, hb, ht]
  · by_cases ht : T x <;> simp [eventIndicator, ha, ht]

/-- The vertices selected by a Boolean sample. -/
def selected {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun v => x v = true

private theorem selected_mono {n : ℕ} {x y : Cube n} (h : x ≤ y) :
    selected x ⊆ selected y := by
  intro v hv
  have hx := (Finset.mem_filter.mp hv).2
  have hbit := h v
  rw [hx] at hbit
  have hy : y v = true := by
    cases hy : y v
    · exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by simpa only [hy] using hbit))
    · rfl
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩

private theorem selected_card_eq_sum {n : ℕ} (x : Cube n) :
    (selected x).card = ∑ v, if x v = true then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [selected]

private theorem selected_card_cons {n : ℕ} (b : Bool) (x : Cube n) :
    (selected (Fin.cons b x)).card = (if b then 1 else 0) + (selected x).card := by
  rw [selected_card_eq_sum, Fin.sum_univ_succ, selected_card_eq_sum]
  simp

/-- The lower tail of the selected cardinality satisfies the binomial
recurrence when both the sample dimension and the cutoff are positive. -/
theorem card_tail_succ (p : ℝ) (n m : ℕ) :
    probability p (fun x : Cube (n + 1) => (selected x).card ≤ m + 1) =
      (1 - p) * probability p (fun x : Cube n => (selected x).card ≤ m + 1) +
        p * probability p (fun x : Cube n => (selected x).card ≤ m) := by
  have hfalse (x : Cube n) : (selected (Fin.cons false x)).card ≤ m + 1 ↔
      (selected x).card ≤ m + 1 := by simp [selected_card_cons]
  have htrue (x : Cube n) : (selected (Fin.cons true x)).card ≤ m + 1 ↔
      (selected x).card ≤ m := by
    rw [selected_card_cons]
    simp only [if_true]
    omega
  have expand (j : ℕ) :
      (fun x : Cube n => if (selected x).card ≤ j then (1 : ℝ) else 0) =
        eventIndicator (fun x : Cube n => (selected x).card ≤ j) := by
    funext x
    by_cases hx : (selected x).card ≤ j <;> simp [eventIndicator, hx]
  simp only [probability, expectation, eventIndicator, hfalse, htrue]
  rw [expand (m + 1), expand m]

/-- The sample contains no `k`-clique in the given graph. -/
def avoids {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (x : Cube n) : Prop :=
  ∀ C : Finset (Fin n), C ⊆ selected x → ¬ G.IsNClique k C

private theorem avoids_down {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    {x y : Cube n} (h : x ≤ y) (hy : avoids G k y) : avoids G k x :=
  fun C sub => hy C (sub.trans (selected_mono h))

/-- Shared-sample avoidance of both colors implies the Boolean sample
size is at most `m` if every larger induced set forces a clique. The right
side is the lower tail of sample cardinality in the Bernoulli product law. -/
theorem avoidance_product_le_card_tail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n k m : ℕ} (G : SimpleGraph (Fin n))
    (forces : ∀ S : Finset (Fin n), m < S.card →
      (∃ C ⊆ S, G.IsNClique k C) ∨ (∃ C ⊆ S, Gᶜ.IsNClique k C)) :
    probability p (avoids G k) * probability p (avoids Gᶜ k) ≤
      probability p (fun x : Cube n => (selected x).card ≤ m) := by
  apply decreasing_event_product_le hp0 hp1
    (fun _ _ h => avoids_down G k h) (fun _ _ h => avoids_down Gᶜ k h)
  intro x hr hb
  by_contra! large
  rcases forces (selected x) large with ⟨C, sub, clique⟩ | ⟨C, sub, clique⟩
  · exact hr C sub clique
  · exact hb C sub clique

#print axioms expectation_mono
#print axioms harris_antitone
#print axioms decreasing_event_product_le
#print axioms card_tail_succ
#print axioms avoidance_product_le_card_tail

end Erdos77.PanelCorrelation
