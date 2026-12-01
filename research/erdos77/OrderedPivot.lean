import Std

/-! Deleting ordered red–blue clique pivots is equivalent to deleting vertices
until the remainder admits the two required color-free parts. -/

namespace Erdos77.OrderedPivot

/-- Red is true and blue is false. A clique is listed without repetitions. -/
def Clique {V : Type} (edge : V → V → Bool) (color : Bool) (size : Nat)
    (vertices : List V) : Prop :=
  vertices.length = size ∧ vertices.Nodup ∧
    ∀ x ∈ vertices, ∀ y ∈ vertices, x ≠ y → edge x y = color

/-- The common vertex ends a red clique and starts a blue clique. -/
def IsPivot {V : Type} (edge : V → V → Bool) (red blue : Nat)
    (rank : V → Nat) (v : V) : Prop :=
  (∃ xs, Clique edge true red xs ∧ v ∈ xs ∧ ∀ x ∈ xs, rank x ≤ rank v) ∧
    (∃ ys, Clique edge false blue ys ∧ v ∈ ys ∧ ∀ y ∈ ys, rank v ≤ rank y)

/-- A split of the complement of the deleted set into the two color-free parts. -/
def IsSplit {V : Type} (edge : V → V → Bool) (red blue : Nat)
    (deleted left right : V → Prop) : Prop :=
  (∀ v, left v → ¬ deleted v) ∧
  (∀ v, right v → ¬ deleted v) ∧
  (∀ v, left v → ¬ right v) ∧
  (∀ v, ¬ deleted v → left v ∨ right v) ∧
  (∀ xs, Clique edge true red xs → ¬ (∀ x ∈ xs, left x)) ∧
  (∀ ys, Clique edge false blue ys → ¬ (∀ y ∈ ys, right y))

private theorem exists_last {V : Type} (rank : V → Nat) (xs : List V)
    (hne : xs ≠ []) : ∃ v ∈ xs, ∀ x ∈ xs, rank x ≤ rank v := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨v, hv, hmax⟩ := ih h
      by_cases hle : rank a ≤ rank v
      · refine ⟨v, List.mem_cons_of_mem a hv, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hmax x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx) (by omega)

private theorem exists_first {V : Type} (rank : V → Nat) (xs : List V)
    (hne : xs ≠ []) : ∃ v ∈ xs, ∀ x ∈ xs, rank v ≤ rank x := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨a, by simp, by simp⟩
    · obtain ⟨v, hv, hmin⟩ := ih h
      by_cases hle : rank v ≤ rank a
      · refine ⟨v, List.mem_cons_of_mem a hv, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hle
        · exact hmin x hx
      · refine ⟨a, by simp, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (by omega) (hmin x hx)

/-- If all pivots belong to the deleted set, the remaining vertices split. -/
theorem split_of_pivots_deleted {V : Type} {edge : V → V → Bool} {red blue : Nat}
    (hr : 0 < red) (hb : 0 < blue) (rank : V → Nat) (deleted : V → Prop)
    (hp : ∀ v, IsPivot edge red blue rank v → deleted v) :
    ∃ left right, IsSplit edge red blue deleted left right := by
  classical
  let Ends : V → Prop := fun v =>
    ∃ xs, Clique edge true red xs ∧ v ∈ xs ∧ ∀ x ∈ xs, rank x ≤ rank v
  let left : V → Prop := fun v => ¬ deleted v ∧ ¬ Ends v
  let right : V → Prop := fun v => ¬ deleted v ∧ Ends v
  refine ⟨left, right, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h
    exact h.1
  · intro v h
    exact h.1
  · intro v hl hright
    exact hl.2 hright.2
  · intro v hv
    by_cases he : Ends v
    · exact Or.inr ⟨hv, he⟩
    · exact Or.inl ⟨hv, he⟩
  · intro xs hc hall
    have hne : xs ≠ [] := by
      intro he
      have hlen := hc.1
      simp [he] at hlen
      omega
    obtain ⟨v, hv, hmax⟩ := exists_last rank xs hne
    exact (hall v hv).2 ⟨xs, hc, hv, hmax⟩
  · intro ys hc hall
    have hne : ys ≠ [] := by
      intro he
      have hlen := hc.1
      simp [he] at hlen
      omega
    obtain ⟨v, hv, hmin⟩ := exists_first rank ys hne
    have hv' : right v := hall v hv
    exact hv'.1 (hp v ⟨hv'.2, ys, hc, hv, hmin⟩)

/-- Order the left part first, deleted vertices next, and the right part last. -/
noncomputable def splitRank {n : Nat} (left right : Fin n → Prop) (v : Fin n) : Nat := by
  classical
  exact if left v then v.val else if right v then 2 * n + v.val else n + v.val

private theorem splitRank_injective {n : Nat} (left right : Fin n → Prop) :
    Function.Injective (splitRank left right) := by
  intro x y he
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  by_cases hxl : left x <;> by_cases hyl : left y <;>
    by_cases hxr : right x <;> by_cases hyr : right y <;>
    simp [splitRank, hxl, hyl, hxr, hyr] at he <;> omega

/-- The ordered split has no pivot outside the deleted set. -/
theorem pivots_deleted_of_split {n red blue : Nat} {edge : Fin n → Fin n → Bool}
    {deleted left right : Fin n → Prop}
    (split : IsSplit edge red blue deleted left right) :
    ∃ rank : Fin n → Nat, Function.Injective rank ∧
      ∀ v, IsPivot edge red blue rank v → deleted v := by
  classical
  obtain ⟨_, _, hdisj, hcover, hred, hblue⟩ := split
  refine ⟨splitRank left right, splitRank_injective left right, ?_⟩
  intro v hp
  by_cases hv : deleted v
  · exact hv
  exfalso
  rcases hcover v hv with hleft | hright
  · obtain ⟨xs, hc, _, hlast⟩ := hp.1
    apply hred xs hc
    intro x hx
    by_cases hn : left x
    · exact hn
    exfalso
    have hle := hlast x hx
    have hxn := x.isLt
    have hvn := v.isLt
    by_cases hxr : right x <;> simp [splitRank, hleft, hn, hxr] at hle <;> omega
  · obtain ⟨ys, hc, _, hfirst⟩ := hp.2
    apply hblue ys hc
    intro y hy
    by_cases hn : right y
    · exact hn
    exfalso
    have hle := hfirst y hy
    have hyn := y.isLt
    have hvn := v.isLt
    have hvnl : ¬ left v := fun hl => hdisj v hl hright
    by_cases hyl : left y <;> simp [splitRank, hvnl, hright, hn, hyl] at hle <;> omega

/-- A set supports a valid split exactly when some ordering localizes every
pivot to that set. -/
theorem split_iff_order_with_pivots_deleted {n red blue : Nat}
    {edge : Fin n → Fin n → Bool} (hr : 0 < red) (hb : 0 < blue)
    (deleted : Fin n → Prop) :
    (∃ left right, IsSplit edge red blue deleted left right) ↔
      ∃ rank : Fin n → Nat, Function.Injective rank ∧
        ∀ v, IsPivot edge red blue rank v → deleted v := by
  constructor
  · rintro ⟨left, right, hs⟩
    exact pivots_deleted_of_split hs
  · rintro ⟨rank, _, hp⟩
    exact split_of_pivots_deleted hr hb rank deleted hp

end Erdos77.OrderedPivot
