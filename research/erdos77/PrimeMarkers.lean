import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sum

/-! A prime extension by a blue clique of markers. Each old vertex is blue-adjacent
to precisely its own marker. -/

namespace Erdos77.PrimeMarkers

open SimpleGraph

variable {U Q V : Type*}

/-- Adjacency denotes the blue colour. The complement gives the red colour. -/
def marked (G : SimpleGraph U) (label : U → Q) : SimpleGraph (U ⊕ Q) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i => label x = i
    | .inr i, .inl x => label x = i
    | .inr i, .inr j => i ≠ j
  symm := by
    constructor
    rintro (x | i) (y | j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (x | i)
    · exact G.irrefl
    · exact fun h => h rfl

/-- All vertices of a module have the same adjacency to each outside vertex. -/
def IsModule (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ z ∉ M, ∀ x ∈ M, ∀ y ∈ M, G.Adj z x ↔ G.Adj z y

def IsPrime (G : SimpleGraph V) : Prop :=
  ∀ M, IsModule G M → M.Subsingleton ∨ M = Set.univ

/-- This condition includes the whole vertex set among the seed modules. -/
def SeparatesModules (G : SimpleGraph U) (label : U → Q) : Prop :=
  ∀ A, IsModule G A → (∀ x ∈ A, ∀ y ∈ A, label x = label y) → A.Subsingleton

def CliqueCap (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k

private theorem two_other_markers [Fintype Q] (hq : 3 ≤ Fintype.card Q) (i : Q) :
    ∃ j l : Q, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
  classical
  have h : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp h
  exact ⟨j, l, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hl).1, hjl⟩

private theorem mixed_module_full [Fintype Q] {G : SimpleGraph U} {label : U → Q}
    (hq : 3 ≤ Fintype.card Q) (onto : Function.Surjective label) {M : Set (U ⊕ Q)}
    (hm : IsModule (marked G label) M) {x : U} (hx : Sum.inl x ∈ M)
    {i : Q} (hi : Sum.inr i ∈ M) : M = Set.univ := by
  classical
  have outside_label (j : Q) (hj : Sum.inr j ∉ M) (y : U) (hy : Sum.inl y ∈ M) :
      label y = j := by
    exact (hm _ hj _ hi _ hy).mp (show j ≠ i from fun e => hj (e ▸ hi))
  have all_markers (j : Q) : Sum.inr j ∈ M := by
    by_contra hj
    have hxj := outside_label j hj x hx
    have member (l : Q) (hl : l ≠ j) : Sum.inr l ∈ M := by
      by_contra h
      exact hl ((outside_label l h x hx).symm.trans hxj)
    obtain ⟨s, t, hsj, htj, hst⟩ := two_other_markers hq j
    obtain ⟨u, hu⟩ := onto s
    have huout : Sum.inl u ∉ M := fun h => hsj (hu.symm.trans (outside_label j hj u h))
    have hut : label u = t := (hm _ huout _ (member s hsj) _ (member t htj)).mp hu
    exact hst (hu.symm.trans hut)
  apply Set.eq_univ_of_forall
  rintro (y | j)
  · by_contra hy
    obtain ⟨j, _, hj, _, _⟩ := two_other_markers hq (label y)
    have : label y = j := (hm _ hy _ (all_markers (label y)) _ (all_markers j)).mp rfl
    exact hj this.symm
  · exact all_markers j

theorem marked_isPrime [Fintype Q] {G : SimpleGraph U} {label : U → Q}
    (hq : 3 ≤ Fintype.card Q) (onto : Function.Surjective label)
    (separates : SeparatesModules G label) : IsPrime (marked G label) := by
  classical
  intro M hm
  by_cases old : ∃ x : U, Sum.inl x ∈ M
  · obtain ⟨x, hx⟩ := old
    by_cases markers : ∃ i : Q, Sum.inr i ∈ M
    · obtain ⟨i, hi⟩ := markers
      exact Or.inr (mixed_module_full hq onto hm hx hi)
    · have noMarker (j : Q) : Sum.inr j ∉ M := fun h => markers ⟨j, h⟩
      let A : Set U := {u | Sum.inl u ∈ M}
      have ha : IsModule G A := by
        intro z hz u hu v hv
        exact hm (.inl z) hz (.inl u) hu (.inl v) hv
      have hs : A.Subsingleton := separates A ha (by
        intro u hu v hv
        have h : label v = label u :=
          (hm _ (noMarker (label u)) (.inl u) hu (.inl v) hv).mp rfl
        exact h.symm)
      left
      rintro (u | i) hu (v | j) hv
      · exact congrArg Sum.inl (hs hu hv)
      · exact (noMarker j hv).elim
      · exact (noMarker i hu).elim
      · exact (noMarker i hu).elim
  · have noOld (x : U) : Sum.inl x ∉ M := fun h => old ⟨x, h⟩
    left
    rintro (u | i) hu (v | j) hv
    · exact (noOld u hu).elim
    · exact (noOld u hu).elim
    · exact (noOld v hv).elim
    · obtain ⟨x, hx⟩ := onto i
      have hxj : label x = j := (hm _ (noOld x) _ hu _ hv).mp hx
      exact congrArg Sum.inr (hx.symm.trans hxj)

theorem marked_cliqueCaps [Fintype Q] {G : SimpleGraph U} {label : U → Q} {k : ℕ}
    (hq : Fintype.card Q ≤ k + 1) (blue : CliqueCap G k) (red : CliqueCap Gᶜ k) :
    CliqueCap (marked G label) (k + 1) ∧ CliqueCap (marked G label)ᶜ (k + 1) := by
  classical
  constructor
  · intro S hS
    have hsplit := Finset.card_toLeft_add_card_toRight (u := S)
    have hold : S.toLeft.card ≤ k := blue _ (by
      intro x hx y hy hxy
      exact hS (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) (Sum.inl_injective.ne hxy))
    rcases S.toLeft.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hmarkers : S.toRight.card ≤ k + 1 := (Finset.card_le_univ _).trans hq
      simp only [h, Finset.card_empty, zero_add] at hsplit
      omega
    · have hmarkers : S.toRight.card ≤ 1 := Finset.card_le_one.mpr (by
        intro i hi j hj
        have hxi : label x = i :=
          hS (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hi) (by simp)
        have hxj : label x = j :=
          hS (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hj) (by simp)
        exact hxi.symm.trans hxj)
      omega
  · intro S hS
    have hsplit := Finset.card_toLeft_add_card_toRight (u := S)
    have hold : S.toLeft.card ≤ k := red _ (by
      intro x hx y hy hxy
      have h := hS (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy) (Sum.inl_injective.ne hxy)
      exact ⟨hxy, h.2⟩)
    have hmarkers : S.toRight.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra hij
      have h := hS (Finset.mem_toRight.mp hi) (Finset.mem_toRight.mp hj) (Sum.inr_injective.ne hij)
      exact h.2 hij)
    omega

end Erdos77.PrimeMarkers
