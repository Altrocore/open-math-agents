import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos77.StoppedPascal

/-- Pascal's kernel, extended by zero outside the nonnegative quadrant. -/
def kernel (x y : ℤ) : ℕ :=
  if 0 ≤ x ∧ 0 ≤ y then (x.toNat + y.toNat).choose x.toNat else 0

theorem kernel_step (x y : ℤ) :
    kernel x y = kernel (x - 1) y + kernel x (y - 1) +
      (if x = 0 ∧ y = 0 then 1 else 0) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx' : ¬ 1 ≤ x := by omega
    simp [kernel, not_le.mpr hx, hx', ne_of_lt hx]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hy' : ¬ 1 ≤ y := by omega
      simp [kernel, not_le.mpr hy, hy', ne_of_lt hy]
    · norm_num [kernel]
    · have hy' : 1 ≤ y := by omega
      simp [kernel, hy.le, hy', ne_of_gt hy]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hy' : ¬ 1 ≤ y := by omega
      simp [kernel, not_le.mpr hy, hy', ne_of_gt hx]
    · have hx' : 1 ≤ x := by omega
      simp [kernel, hx.le, hx', ne_of_gt hx]
    · have hx' : 0 ≤ x - 1 := by omega
      have hy' : 0 ≤ y - 1 := by omega
      have ex : x.toNat = (x - 1).toNat + 1 := by omega
      have ey : y.toNat = (y - 1).toNat + 1 := by omega
      simp only [kernel, hx.le, hy.le, hx', hy', true_and, if_true, ne_of_gt hx,
        false_and, if_false, Nat.add_zero]
      rw [ex, ey]
      rw [show (x - 1).toNat + 1 + ((y - 1).toNat + 1) =
        ((x - 1).toNat + ((y - 1).toNat + 1)) + 1 by omega, Nat.choose_succ_succ]
      simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Contribution of inflows `w j` at cells `(anchor,j)`. -/
def potential (T anchor : ℕ) (w : ℕ → ℕ) (a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (T + 1), w j * kernel ((a : ℤ) - anchor) ((b : ℤ) - j)

theorem potential_step (T anchor : ℕ) (w : ℕ → ℕ) (a b : ℕ)
    (hb : b + 1 ≤ T) :
    potential T anchor w (a + 1) (b + 1) =
      potential T anchor w a (b + 1) + potential T anchor w (a + 1) b +
        (if a + 1 = anchor then w (b + 1) else 0) := by
  simp only [potential]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ j ∈ Finset.range (T + 1),
        (w j * kernel ((a : ℤ) - anchor) (((b + 1 : ℕ) : ℤ) - j) +
         w j * kernel (((a + 1 : ℕ) : ℤ) - anchor) ((b : ℤ) - j) +
         (if a + 1 = anchor ∧ b + 1 = j then w j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [kernel_step (((a + 1 : ℕ) : ℤ) - anchor) (((b + 1 : ℕ) : ℤ) - j)]
      have ha : (((a + 1 : ℕ) : ℤ) - anchor) - 1 = (a : ℤ) - anchor := by omega
      have hb' : (((b + 1 : ℕ) : ℤ) - j) - 1 = (b : ℤ) - j := by omega
      rw [ha, hb', Nat.mul_add, Nat.mul_add]
      have e : (((a + 1 : ℕ) : ℤ) - anchor = 0 ∧
          ((b + 1 : ℕ) : ℤ) - j = 0) ↔ a + 1 = anchor ∧ b + 1 = j := by omega
      rw [if_congr e rfl rfl]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      by_cases h : a + 1 = anchor
      · simp only [h, true_and, if_true]
        rw [Finset.sum_eq_single (b + 1)]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp [Finset.mem_range, show b + 1 < T + 1 by omega]
      · simp [h]

/-- Inflows along the first axis and first side of the stopped square. -/
def axis (q j : ℕ) : ℕ := if q < j then 1 else 0

def side (f : ℕ → ℕ → ℕ) (q j : ℕ) : ℕ :=
  if 2 ≤ j ∧ j ≤ q then f q j else 0

def column (f : ℕ → ℕ → ℕ) (T q a b : ℕ) : ℕ :=
  potential T 2 (axis q) a b + potential T (q + 1) (side f q) a b

theorem column_step (f : ℕ → ℕ → ℕ) (T q a b : ℕ) (hb : b + 1 ≤ T) :
    column f T q (a + 1) (b + 1) =
      column f T q a (b + 1) + column f T q (a + 1) b +
      ((if a + 1 = 2 then axis q (b + 1) else 0) +
        (if a + 1 = q + 1 then side f q (b + 1) else 0)) := by
  unfold column
  rw [potential_step T 2 _ a b hb, potential_step T (q + 1) _ a b hb]
  omega

def bound (f : ℕ → ℕ → ℕ) (T q a b : ℕ) : ℕ :=
  column f T q a b + column (fun x y => f y x) T q b a

/-- Stopped Pascal expansion on a finite rectangle, with separate axis sums
and no symmetry assumption. Unfold `bound`, `potential` and `kernel` for the
explicit binomial coefficients. -/
theorem rectangle (f : ℕ → ℕ → ℕ) (T q A B : ℕ)
    (hq : 2 ≤ q) (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAT : A ≤ T) (hBT : B ≤ T) (hout : q < A ∨ q < B)
    (hleft : ∀ j, 1 ≤ j → j ≤ T → f 1 j ≤ 1)
    (hright : ∀ j, 1 ≤ j → j ≤ T → f j 1 ≤ 1)
    (step : ∀ i j, 2 ≤ i → 2 ≤ j → i ≤ T → j ≤ T →
      f i j ≤ f (i - 1) j + f i (j - 1)) :
    f A B ≤ bound f T q A B := by
  have aux (s : ℕ) : ∀ a b, a + b = s → 2 ≤ a → 2 ≤ b → a ≤ T → b ≤ T →
      q < a ∨ q < b → f a b ≤ bound f T q a b := by
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hs ha hb hat hbt hab
      obtain ⟨a, rfl⟩ : ∃ a' : ℕ, a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b' : ℕ, b = b' + 1 := ⟨b - 1, by omega⟩
      have prev (g : ℕ → ℕ → ℕ) (x y : ℕ) (hx : 2 ≤ x + 1) (hy : 2 ≤ y + 1)
          (hxy : q < x + 1 ∨ q < y + 1)
          (haxis : g 1 (y + 1) ≤ 1)
          (hlive : 2 ≤ x → q < x ∨ q < y + 1 →
            g x (y + 1) ≤ bound g T q x (y + 1)) :
          g x (y + 1) ≤ bound g T q x (y + 1) +
            ((if x + 1 = 2 then axis q (y + 1) else 0) +
             (if x + 1 = q + 1 then side g q (y + 1) else 0)) := by
        by_cases h : x = 1
        · have hqy : q < y + 1 := by omega
          simp [h, axis, hqy] at haxis ⊢
          omega
        · by_cases ho : q < x ∨ q < y + 1
          · have hle := hlive (by omega) ho
            omega
          · have he : x = q := by omega
            have hq' : y + 1 ≤ q := by omega
            simp [he, side, hy, hq']
            omega
      have left := prev f a b ha hb hab (hleft (b + 1) (by omega) hbt)
        (fun hx ho => ih (a + (b + 1)) (by omega) a (b + 1) rfl hx hb (by omega) hbt ho)
      have right := prev (fun x y => f y x) b a hb ha (Or.comm.mp hab)
        (hright (a + 1) (by omega) hat)
        (fun hx ho => by
          have h := ih ((a + 1) + b) (by omega) (a + 1) b rfl ha hx hat (by omega)
            (Or.comm.mp ho)
          simpa [bound, Nat.add_comm] using h)
      have recurrence := step (a + 1) (b + 1) ha hb hat hbt
      simp only [Nat.add_sub_cancel] at recurrence
      unfold bound at left right ⊢
      rw [column_step f T q a b hbt,
          column_step (fun x y => f y x) T q b a hat]
      change f (a + 1) b ≤ column (fun x y => f y x) T q b (a + 1) +
        column f T q (a + 1) b + _ at right
      omega
  exact aux (A + B) A B rfl hA hB hAT hBT hout

theorem kernel_nat (a b c d : ℕ) (hc : c ≤ a) (hd : d ≤ b) :
    kernel ((a : ℤ) - c) ((b : ℤ) - d) =
      (a - c + (b - d)).choose (b - d) := by
  have h1 : 0 ≤ (a : ℤ) - c := by omega
  have h2 : 0 ≤ (b : ℤ) - d := by omega
  have e1 : ((a : ℤ) - c).toNat = a - c := by omega
  have e2 : ((b : ℤ) - d).toNat = b - d := by omega
  simp only [kernel, h1, h2, true_and, if_true, e1, e2]
  exact Nat.choose_symm_add

/-- Diagonal stopped-Pascal bound, with the axis term left as a binomial sum. -/
theorem diagonal_sum (f : ℕ → ℕ → ℕ) (q t : ℕ) (hq : 2 ≤ q) (hqt : q < t)
    (symm : ∀ i j, f i j = f j i)
    (axis_bound : ∀ j, 1 ≤ j → j ≤ t → f 1 j ≤ 1)
    (step : ∀ i j, 2 ≤ i → 2 ≤ j → i ≤ t → j ≤ t →
      f i j ≤ f (i - 1) j + f i (j - 1)) :
    f t t ≤ 2 * (
      (∑ j ∈ Finset.Icc (q + 1) t, (2 * t - j - 2).choose (t - j)) +
      (∑ j ∈ Finset.Icc 2 q, (2 * t - q - j - 1).choose (t - j) * f q j)) := by
  have h := rectangle f t q t t hq (by omega) (by omega) le_rfl le_rfl (Or.inl hqt)
    axis_bound (fun j hj h' => by rw [symm j 1]; exact axis_bound j hj h') step
  have he : (fun x y => f y x) = f := by
    funext x y
    exact symm y x
  rw [bound, he, ← two_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  unfold column
  congr 1
  · have eqFilter : ((Finset.range (t + 1)).filter (fun j => q < j)) =
        Finset.Icc (q + 1) t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← eqFilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjq : q < j
    · have hjt := Finset.mem_range.mp hj
      simp only [axis, hjq, if_true, one_mul]
      rw [kernel_nat t t 2 j (by omega) (by omega)]
      congr 1; omega
    · simp [axis, hjq]
  · have eqFilter : ((Finset.range (t + 1)).filter (fun j => 2 ≤ j ∧ j ≤ q)) =
        Finset.Icc 2 q := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [← eqFilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjq : 2 ≤ j ∧ j ≤ q
    · have hjt := Finset.mem_range.mp hj
      simp [side, hjq]
      rw [← Nat.cast_add_one]
      rw [kernel_nat t t (q + 1) j (by omega) (by omega), Nat.mul_comm]
      congr 2; omega
    · simp [side, hjq]

theorem axis_sum (q t : ℕ) (hq : 2 ≤ q) (hqt : q < t) :
    (∑ j ∈ Finset.Icc (q + 1) t, (2 * t - j - 2).choose (t - j)) =
      (2 * t - q - 2).choose (t - q - 1) := by
  calc
    _ = ∑ i ∈ Finset.Icc (t - 2) (2 * t - q - 3), i.choose (t - 2) := by
      refine Finset.sum_bij (fun j _ => 2 * t - j - 2) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro a ha b hb he
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨2 * t - i - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact Nat.choose_symm_of_eq_add (by omega)
    _ = _ := by
      rw [Nat.sum_Icc_choose]
      have e : 2 * t - q - 3 + 1 = 2 * t - q - 2 := by omega
      rw [e]
      exact Nat.choose_symm_of_eq_add (by omega)

/-- Stopped Pascal expansion on the square, with the axis contribution
summed in closed form. Specializing `f` to the Ramsey numbers gives the
finite inequality used by the asymmetric checkpoint certificate. -/
theorem diagonal (f : ℕ → ℕ → ℕ) (q t : ℕ) (hq : 2 ≤ q) (hqt : q < t)
    (symm : ∀ i j, f i j = f j i)
    (axis_bound : ∀ j, 1 ≤ j → j ≤ t → f 1 j ≤ 1)
    (step : ∀ i j, 2 ≤ i → 2 ≤ j → i ≤ t → j ≤ t →
      f i j ≤ f (i - 1) j + f i (j - 1)) :
    f t t ≤ 2 * (2 * t - q - 2).choose (t - q - 1) +
      2 * ∑ j ∈ Finset.Icc 2 q, (2 * t - q - j - 1).choose (t - j) * f q j := by
  simpa only [axis_sum q t hq hqt, Nat.mul_add] using
    diagonal_sum f q t hq hqt symm axis_bound step

end Erdos77.StoppedPascal

#print axioms Erdos77.StoppedPascal.rectangle
#print axioms Erdos77.StoppedPascal.diagonal

namespace Erdos77.StoppedPascal

open SimpleGraph

private def Forces (r s n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree r ∧ Gᶜ.CliqueFree s)

private theorem classical_eq_inf (r s : ℕ) :
    classicalRamsey r s = sInf {n | Forces r s n} := by
  classical
  simp only [classicalRamsey, graphRamsey, Forces, not_and_or,
    not_cliqueFree_iff_top_isContained]

private theorem forces_choose (r s : ℕ) : Forces r s ((s + r).choose s) := by
  classical
  intro G free
  let color (T : Finset (Fin ((s + r).choose s))) := decide (G.IsClique (T : Set _))
  have edgeColor (x y : Fin ((s + r).choose s)) (hxy : x ≠ y) :
      color {x, y} = decide (G.Adj x y) := by simp [color, hxy]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose s r color Finset.univ (by simp) with
    ⟨T, _, size, mono⟩ | ⟨T, _, size, mono⟩
  · apply free.2 T
    refine ⟨?_, size⟩
    intro x hx y hy hxy
    have bits := mono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [edgeColor x y hxy] at bits
    exact ⟨hxy, of_decide_eq_false bits⟩
  · apply free.1 T
    refine ⟨?_, size⟩
    intro x hx y hy hxy
    have bits := mono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [edgeColor x y hxy] at bits
    exact of_decide_eq_true bits

private theorem forces_canonical (r s : ℕ) : Forces r s (classicalRamsey r s) := by
  rw [classical_eq_inf]
  exact Nat.sInf_mem (s := {n | Forces r s n}) ⟨_, forces_choose r s⟩

theorem classical_symm (r s : ℕ) : classicalRamsey r s = classicalRamsey s r := by
  rw [classical_eq_inf, classical_eq_inf]
  congr 1
  ext n
  change Forces r s n ↔ Forces s r n
  constructor <;> intro h G free
  · exact h Gᶜ ⟨free.2, by simpa using free.1⟩
  · exact h Gᶜ ⟨free.2, by simpa using free.1⟩

theorem classical_one_le (s : ℕ) : classicalRamsey 1 s ≤ 1 := by
  rw [classical_eq_inf]
  apply Nat.sInf_le
  change Forces 1 s 1
  intro G free
  exact free.1 {0} (by simp)

private theorem neighbor_size_lt {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (v : α) {r s : ℕ} (hr : 1 ≤ r)
    (red : G.CliqueFree r) (blue : Gᶜ.CliqueFree s) :
    (Finset.univ.filter (G.Adj v)).card < classicalRamsey (r - 1) s := by
  classical
  by_contra! h
  let S : Finset α := Finset.univ.filter (G.Adj v)
  have hcard : Fintype.card (Fin (classicalRamsey (r - 1) s)) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact h
  let j₀ := (Function.Embedding.nonempty_of_card_le hcard).some
  let j : Fin (classicalRamsey (r - 1) s) ↪ α := j₀.trans (.subtype _)
  let H := G.comap j
  let emb : H ↪g G := SimpleGraph.Embedding.comap j G
  let embc : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
  apply (forces_canonical (r - 1) s) H
  refine ⟨?_, CliqueFree.comap embc.isContained blue⟩
  intro X clique
  have mapped : G.IsNClique (r - 1) (X.map j) := by
    refine ⟨?_, by simpa using clique.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact clique.isClique ha hb (fun hab => hxy (congrArg j hab))
  have enlarged := mapped.insert (a := v) fun x hx => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp (j₀ a).property).2
  rw [Nat.sub_add_cancel hr] at enlarged
  exact red _ enlarged

theorem classical_pascal (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    classicalRamsey r s ≤ classicalRamsey (r - 1) s + classicalRamsey r (s - 1) := by
  classical
  let n := classicalRamsey (r - 1) s + classicalRamsey r (s - 1)
  rw [classical_eq_inf]
  apply Nat.sInf_le
  change Forces r s n
  intro G free
  have hn : 0 < n := by
    by_contra! hz
    have hzero : classicalRamsey (r - 1) s = 0 := by dsimp [n] at hz; omega
    have h := forces_canonical (r - 1) s
    rw [hzero] at h
    exact h ⊥ ⟨cliqueFree_of_card_lt (by simpa using (show 0 < r - 1 by omega)),
      cliqueFree_of_card_lt (by simpa using (show 0 < s by omega))⟩
  let v : Fin n := ⟨0, hn⟩
  have red := neighbor_size_lt G v (by omega) free.1 free.2
  have blue := neighbor_size_lt Gᶜ v (by omega) free.2 (by simpa using free.1)
  rw [classical_symm (s - 1) r] at blue
  let S : Finset (Fin n) := Finset.univ.erase v
  have red_eq : Finset.univ.filter (G.Adj v) = S.filter (G.Adj v) := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ⟨fun h => ⟨h.ne.symm, h⟩, And.right⟩
  have blue_eq : Finset.univ.filter (Gᶜ.Adj v) = S.filter (fun x => ¬ G.Adj v x) := by
    ext x
    simp [S, compl_adj, ne_comm]
  rw [red_eq] at red
  rw [blue_eq] at blue
  have hcount := S.card_filter_add_card_filter_not (G.Adj v)
  have hS : S.card = n - 1 := by simp [S]
  dsimp [n] at hS
  omega

/-- The stopped-Pascal inequality for the canonical Ramsey numbers in Erdős #77. -/
theorem classical_diagonal (q t : ℕ) (hq : 2 ≤ q) (hqt : q < t) :
    diagonalRamsey t ≤ 2 * (2 * t - q - 2).choose (t - q - 1) +
      2 * ∑ j ∈ Finset.Icc 2 q, (2 * t - q - j - 1).choose (t - j) *
        classicalRamsey q j := by
  exact diagonal classicalRamsey q t hq hqt classical_symm
    (fun j _ _ => classical_one_le j) (fun i j hi hj _ _ => classical_pascal i j hi hj)

end Erdos77.StoppedPascal

#print axioms Erdos77.StoppedPascal.classical_diagonal
