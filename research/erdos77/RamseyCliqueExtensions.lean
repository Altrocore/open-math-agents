import MixedCap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting ordered monochromatic clique extensions using the actual
off-diagonal Ramsey numbers. -/

namespace Erdos77.RamseyCliqueExtensions

open SimpleGraph Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V]

/-- A coloring avoiding red order `a` and blue order `b` is smaller than
the classical off-diagonal Ramsey number. -/
theorem card_lt_classicalRamsey {a b : ℕ} (G : SimpleGraph V)
    (red : G.CliqueFree a) (blue : Gᶜ.CliqueFree b) :
    Fintype.card V < classicalRamsey a b := by
  classical
  let F : Set ℕ := {n | ∀ H : SimpleGraph (Fin n), ¬ (H.CliqueFree a ∧ Hᶜ.CliqueFree b)}
  have eq : classicalRamsey a b = sInf F := by
    simp only [F, classicalRamsey, graphRamsey, not_and_or, not_cliqueFree_iff_top_isContained]
  let k := max a b + 1
  have witness : diagonalRamsey k ∈ F := by
    intro H hH
    have h := MixedCap.card_lt_diagonalRamsey (show 1 ≤ k by omega) H
      (hH.1.mono (show a ≤ k by dsimp [k]; omega))
      (hH.2.mono (show b ≤ k by dsimp [k]; omega))
    simp at h
  have forced : classicalRamsey a b ∈ F := eq ▸ Nat.sInf_mem ⟨_, witness⟩
  by_contra! large
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (classicalRamsey a b)) ≤ Fintype.card V by simpa using large)
  let H := G.comap e
  let emb : H ↪g G := SimpleGraph.Embedding.comap e G
  exact forced H ⟨CliqueFree.comap emb.isContained red,
    CliqueFree.comap (SimpleGraph.Embedding.complEquiv emb).isContained blue⟩

/-- The candidates for the next vertex after the prefix with vertex set `C`. -/
noncomputable def nextVertices (G : SimpleGraph V) (C : Finset V) : Finset V :=
  univ.filter fun y => ∀ x ∈ C, G.Adj x y

@[simp] theorem mem_nextVertices {G : SimpleGraph V} {C : Finset V} {y : V} :
    y ∈ nextVertices G C ↔ ∀ x ∈ C, G.Adj x y := by simp [nextVertices]

/-- For a clique of cardinality `j`, the common neighborhood has fewer than
`R(a-j,b)` vertices. This includes the empty prefix. -/
theorem nextVertices_card_lt_ramsey {a b : ℕ} {G : SimpleGraph V} (red : G.CliqueFree a)
    (blue : Gᶜ.CliqueFree b) {C : Finset V} (clique : G.IsClique (C : Set V)) :
    (nextVertices G C).card < classicalRamsey (a-C.card) b := by
  classical
  let S : Set V := ↑(nextVertices G C)
  have csmall : C.card < a := by
    by_contra! large
    exact red.mono large C ⟨clique, rfl⟩
  have r : G.CliqueFreeOn S (a-C.card) := by
    intro T hT hcl
    have cross {x y : V} (hx : x ∈ C) (hy : y ∈ T) : G.Adj x y :=
      mem_nextVertices.mp (hT hy) x hx
    have disj : Disjoint C T := disjoint_left.mpr fun _ hx hy => (cross hx hy).ne rfl
    apply red (C ∪ T)
    refine ⟨?_, ?_⟩
    · rw [coe_union]
      exact Set.pairwise_union.mpr ⟨clique, hcl.isClique, fun _ hx _ hy _ =>
        ⟨cross hx hy, (cross hx hy).symm⟩⟩
    · rw [card_union_of_disjoint disj, hcl.card_eq]
      omega
  have rc := (G.cliqueFree_induce_iff S _).mpr r
  have bc := (Gᶜ.cliqueFree_induce_iff S _).mpr (blue.cliqueFreeOn (s := S))
  have comm : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext x y
    change (x ≠ y ∧ ¬G.Adj x.1 y.1) ↔ (x.1 ≠ y.1 ∧ ¬G.Adj x.1 y.1)
    exact ⟨fun h => ⟨fun eq => h.1 (Subtype.ext eq), h.2⟩,
      fun h => ⟨fun eq => h.1 (congrArg Subtype.val eq), h.2⟩⟩
  rw [← comm] at bc
  have h := card_lt_classicalRamsey (G.induce S) rc bc
  change Fintype.card ↥(nextVertices G C) < _ at h
  rwa [Fintype.card_coe] at h

/-- Maximum branching factor after a prefix of `j` vertices on an `n`-vertex host. -/
noncomputable def extensionBound (n a b j : ℕ) : ℕ := min (n-j) (classicalRamsey (a-j) b - 1)

theorem nextVertices_card_le {a b : ℕ} {G : SimpleGraph V} (red : G.CliqueFree a)
    (blue : Gᶜ.CliqueFree b) {C : Finset V} (clique : G.IsClique (C : Set V)) :
    (nextVertices G C).card ≤ extensionBound (Fintype.card V) a b C.card := by
  classical
  refine le_min ?_ (by have := nextVertices_card_lt_ramsey red blue clique; omega)
  have sub : nextVertices G C ⊆ univ \ C := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_nextVertices.mp hx x h).ne rfl⟩
  simpa only [card_sdiff_of_subset (subset_univ C), card_univ] using card_le_card sub

/-- Lists of successive extensions of a fixed prefix, in their actual order. -/
noncomputable def orderedExtensions (G : SimpleGraph V) (C : Finset V) :
    ℕ → Finset (List V)
  | 0 => {[]}
  | d+1 => (nextVertices G C).biUnion fun x =>
      (orderedExtensions G (insert x C) d).image (List.cons x)

/-- Membership specifies exactly the ordered suffixes which extend the prefix.
Pairwise adjacency in the list implies that all its entries are distinct. -/
theorem mem_orderedExtensions {G : SimpleGraph V} {C : Finset V} {d : ℕ} {l : List V} :
    l ∈ orderedExtensions G C d ↔
      l.length = d ∧ l.Pairwise G.Adj ∧ ∀ x ∈ C, ∀ y ∈ l, G.Adj x y := by
  classical
  induction d generalizing C l with
  | zero => cases l <;> simp [orderedExtensions]
  | succ d ih =>
    cases l with
    | nil => simp [orderedExtensions]
    | cons x l =>
      have cons : x :: l ∈ orderedExtensions G C (d+1) ↔
          x ∈ nextVertices G C ∧ l ∈ orderedExtensions G (insert x C) d := by
        simp [orderedExtensions]
      rw [cons, ih, mem_nextVertices, List.pairwise_cons]
      simp only [List.length_cons, Nat.add_right_cancel_iff, mem_insert, List.mem_cons]
      constructor
      · rintro ⟨hx, len, pairs, cross⟩
        exact ⟨len, ⟨cross x (Or.inl rfl), pairs⟩, fun w hw z hz =>
          hz.elim (fun h => h ▸ hx w hw) (fun h => cross w (Or.inr hw) z h)⟩
      · rintro ⟨len, ⟨adj, pairs⟩, cross⟩
        exact ⟨fun w hw => cross w hw x (Or.inl rfl), len, pairs,
          fun w hw z hz => hw.elim (fun h => h ▸ adj z hz) (fun h => cross w h z (Or.inr hz))⟩

/-- The number of ordered extensions of any fixed clique is bounded by the
product of its successive off-diagonal common-neighborhood bounds. -/
theorem orderedExtensions_card_le {a b : ℕ} {G : SimpleGraph V} (red : G.CliqueFree a)
    (blue : Gᶜ.CliqueFree b) {C : Finset V} (clique : G.IsClique (C : Set V)) (d : ℕ) :
    (orderedExtensions G C d).card ≤
      ∏ i ∈ range d, extensionBound (Fintype.card V) a b (C.card + i) := by
  classical
  induction d generalizing C with
  | zero => simp [orderedExtensions]
  | succ d ih =>
    let bound := extensionBound (Fintype.card V) a b
    let P := ∏ i ∈ range d, bound (C.card + (i+1))
    have branch (x : V) (hx : x ∈ nextVertices G C) :
        ((orderedExtensions G (insert x C) d).image (List.cons x)).card ≤ P := by
      have ext : G.IsClique (insert x (C : Set V)) :=
        clique.insert fun w hw _ => (mem_nextVertices.mp hx w hw).symm
      have fresh : x ∉ C := fun h => (mem_nextVertices.mp hx x h).ne rfl
      apply card_image_le.trans
      have shift (i : ℕ) : C.card + 1 + i = C.card + (i+1) := by omega
      simpa only [P, bound, card_insert_of_notMem fresh, shift] using
        ih (C := insert x C) (by simpa only [coe_insert] using ext)
    calc
      (orderedExtensions G C (d+1)).card ≤
          ∑ x ∈ nextVertices G C, ((orderedExtensions G (insert x C) d).image (List.cons x)).card :=
        card_biUnion_le
      _ ≤ ∑ _x ∈ nextVertices G C, P := sum_le_sum branch
      _ = (nextVertices G C).card * P := by simp
      _ ≤ bound C.card * P := Nat.mul_le_mul_right _ (nextVertices_card_le red blue clique)
      _ = _ := by rw [prod_range_succ']; simp [P, bound, Nat.mul_comm]

/-- The fixed-first-vertex case used for an anchored block in a counting argument. -/
theorem anchored_orderedExtensions_card_le {a b : ℕ} {G : SimpleGraph V} (red : G.CliqueFree a)
    (blue : Gᶜ.CliqueFree b) (v : V) (d : ℕ) :
    (orderedExtensions G {v} d).card ≤
      ∏ i ∈ range d, extensionBound (Fintype.card V) a b (1+i) := by
  simpa using orderedExtensions_card_le red blue (C := {v}) (by simp) d

#print axioms nextVertices_card_lt_ramsey
#print axioms mem_orderedExtensions
#print axioms anchored_orderedExtensions_card_le

end Erdos77.RamseyCliqueExtensions
