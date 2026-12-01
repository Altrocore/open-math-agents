import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Boolean normalization and finite counting for row-copying Ramsey extensions.
A cotree records the red and blue joins within one normalized clone family. -/

open scoped BigOperators Classical

namespace Erdos77.SwitchCloneBound

/-- Switch an edge color when the endpoint parities differ. -/
def switchedColor (p q color : Bool) : Bool :=
  if p != q then !color else color

/-- Copying or complementing a row becomes literal copying after the newborn
is assigned its parent's parity, flipped exactly for complementary copying. -/
theorem normalize_copied_row (parent target flip color : Bool) :
    switchedColor (if flip then !parent else parent) target
        (if flip then !color else color) =
      switchedColor parent target color := by
  cases parent <;> cases target <;> cases flip <;> cases color <;> rfl

/-- Within one parity, switching leaves all edge colors unchanged. -/
theorem switchedColor_same (p color : Bool) :
    switchedColor p p color = color := by
  cases p <;> rfl

/-- A binary cotree for a family assembled by repeated true or false
twin replacement. The two branches are joined in the indicated color. -/
inductive Cotree where
  | leaf
  | red (left right : Cotree)
  | blue (left right : Cotree)

def Cotree.order : Cotree → ℕ
  | .leaf => 1
  | .red l r | .blue l r => l.order + r.order

def Cotree.redRank : Cotree → ℕ
  | .leaf => 1
  | .red l r => l.redRank + r.redRank
  | .blue l r => max l.redRank r.redRank

def Cotree.blueRank : Cotree → ℕ
  | .leaf => 1
  | .red l r => max l.blueRank r.blueRank
  | .blue l r => l.blueRank + r.blueRank

/-- The number of leaves in a cotree is bounded by the product of the two
monochromatic clique ranks. -/
theorem Cotree.order_le_rank_product (T : Cotree) :
    T.order ≤ T.redRank * T.blueRank := by
  induction T with
  | leaf => decide
  | red l r hl hr =>
      change l.order + r.order ≤ (l.redRank + r.redRank) * max l.blueRank r.blueRank
      rw [Nat.add_mul]
      exact Nat.add_le_add (hl.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
        (hr.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
  | blue l r hl hr =>
      change l.order + r.order ≤ max l.redRank r.redRank * (l.blueRank + r.blueRank)
      rw [Nat.mul_add]
      exact Nat.add_le_add (hl.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
        (hr.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))

variable {I : Type*} [Fintype I]

/-- At one parity only a bounded number of origins can be rich in either
color. The rest have small order by the rank product bound. -/
theorem one_parity_bound (size red blue : I → ℕ) (d t R : ℕ)
    (hsize : ∀ i, size i ≤ red i * blue i)
    (redCap : ∀ i, red i ≤ t - 1)
    (blueCap : ∀ i, blue i ≤ t - 1)
    (redRich : (Finset.univ.filter fun i => d ≤ red i).card ≤ R)
    (blueRich : (Finset.univ.filter fun i => d ≤ blue i).card ≤ R) :
    (∑ i, size i) ≤ Fintype.card I * (d - 1)^2 + (R + R) * (t - 1)^2 := by
  let rich := Finset.univ.filter (fun i => d ≤ red i ∨ d ≤ blue i)
  have hr : rich.card ≤ R + R := by
    let A := Finset.univ.filter (fun i => d ≤ red i)
    let B := Finset.univ.filter (fun i => d ≤ blue i)
    have sub : rich ⊆ A ∪ B := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_union.mpr (h.imp
        (fun ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        (fun hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le A B).trans
      (Nat.add_le_add redRich blueRich))
  have point (i : I) : size i ≤ (d - 1)^2 + (if i ∈ rich then (t - 1)^2 else 0) := by
    by_cases hi : i ∈ rich
    · have h := (hsize i).trans (Nat.mul_le_mul (redCap i) (blueCap i))
      simp only [if_pos hi, pow_two]
      omega
    · have notRich : ¬ (d ≤ red i ∨ d ≤ blue i) := fun h => hi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hred : red i ≤ d - 1 := by
        have h : ¬ d ≤ red i := fun h => notRich (.inl h)
        omega
      have hblue : blue i ≤ d - 1 := by
        have h : ¬ d ≤ blue i := fun h => notRich (.inr h)
        omega
      simpa [hi, pow_two] using (hsize i).trans (Nat.mul_le_mul hred hblue)
  calc
    (∑ i, size i) ≤ ∑ i, ((d - 1)^2 + (if i ∈ rich then (t - 1)^2 else 0)) :=
      Finset.sum_le_sum fun i _ => point i
    _ = Fintype.card I * (d - 1)^2 + rich.card * (t - 1)^2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ Fintype.card I * (d - 1)^2 + (R + R) * (t - 1)^2 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _

/-- Counting the two parities gives the finite signed-family upper bound. -/
theorem two_parity_bound (size red blue : Bool → I → ℕ) (d t R : ℕ)
    (hsize : ∀ b i, size b i ≤ red b i * blue b i)
    (redCap : ∀ b i, red b i ≤ t - 1)
    (blueCap : ∀ b i, blue b i ≤ t - 1)
    (redRich : ∀ b, (Finset.univ.filter fun i => d ≤ red b i).card ≤ R)
    (blueRich : ∀ b, (Finset.univ.filter fun i => d ≤ blue b i).card ≤ R) :
    (∑ i, size false i) + (∑ i, size true i) ≤
      2 * Fintype.card I * (d - 1)^2 + 4 * R * (t - 1)^2 := by
  have hb (b : Bool) := one_parity_bound (size b) (red b) (blue b) d t R
    (hsize b) (redCap b) (blueCap b) (redRich b) (blueRich b)
  have h := Nat.add_le_add (hb false) (hb true)
  convert h using 1
  ring

#print axioms normalize_copied_row
#print axioms switchedColor_same
#print axioms Cotree.order_le_rank_product
#print axioms one_parity_bound
#print axioms two_parity_bound

end Erdos77.SwitchCloneBound
