import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! Compatibility of maximum-size full cubes under a directed difference bound. -/

namespace Erdos77.TopCubeCompatibility

open Finset

variable {V : Type*} [DecidableEq V]

/-- Two top cubes agree wherever both fix a coordinate. The proof only
needs each cube's lower and upper endpoints. -/
theorem outside_agreement_of_extremes {A B S T : Finset V} {t : ℕ}
    (hAS : Disjoint A S) (hBT : Disjoint B T)
    (hS : S.card = t) (hT : T.card = t)
    (hForward : ((A ∪ S) \ B).card ≤ t)
    (hBackward : ((B ∪ T) \ A).card ≤ t) :
    ∀ v, v ∉ S → v ∉ T → (v ∈ A ↔ v ∈ B) := by
  let forwardParts := (S \ B) ∪ (T ∩ A)
  let backwardParts := (T \ A) ∪ (S ∩ B)
  have hForwardDisjoint : Disjoint (S \ B) (T ∩ A) := by
    apply Finset.disjoint_left.mpr
    intro v hLeft hRight
    exact Finset.disjoint_left.mp hAS (mem_inter.mp hRight).2 (mem_sdiff.mp hLeft).1
  have hBackwardDisjoint : Disjoint (T \ A) (S ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro v hLeft hRight
    exact Finset.disjoint_left.mp hBT (mem_inter.mp hRight).2 (mem_sdiff.mp hLeft).1
  have hForwardSub : forwardParts ⊆ (A ∪ S) \ B := by
    intro v hv
    rcases mem_union.mp hv with hs | hta
    · exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_sdiff.mp hs).1), (mem_sdiff.mp hs).2⟩
    · obtain ⟨ht, ha⟩ := mem_inter.mp hta
      exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl ha),
        fun hb => Finset.disjoint_left.mp hBT hb ht⟩
  have hBackwardSub : backwardParts ⊆ (B ∪ T) \ A := by
    intro v hv
    rcases mem_union.mp hv with ht | hsb
    · exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_sdiff.mp ht).1), (mem_sdiff.mp ht).2⟩
    · obtain ⟨hs, hb⟩ := mem_inter.mp hsb
      exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hb),
        fun ha => Finset.disjoint_left.mp hAS ha hs⟩
  have hSum : forwardParts.card + backwardParts.card = t + t := by
    change ((S \ B) ∪ (T ∩ A)).card + ((T \ A) ∪ (S ∩ B)).card = t + t
    rw [Finset.card_union_of_disjoint hForwardDisjoint,
      Finset.card_union_of_disjoint hBackwardDisjoint]
    have hSplitS := Finset.card_sdiff_add_card_inter S B
    have hSplitT := Finset.card_sdiff_add_card_inter T A
    omega
  have hForwardSize := Finset.card_le_card hForwardSub
  have hBackwardSize := Finset.card_le_card hBackwardSub
  have hForwardEq : forwardParts = (A ∪ S) \ B :=
    Finset.eq_of_subset_of_card_le hForwardSub (by omega)
  have hBackwardEq : backwardParts = (B ∪ T) \ A :=
    Finset.eq_of_subset_of_card_le hBackwardSub (by omega)
  intro v hvs hvt
  constructor
  · intro ha
    by_contra hb
    have hv : v ∈ (A ∪ S) \ B := mem_sdiff.mpr ⟨mem_union.mpr (Or.inl ha), hb⟩
    rw [← hForwardEq] at hv
    change v ∈ (S \ B) ∪ (T ∩ A) at hv
    simp [hvs, hvt] at hv
  · intro hb
    by_contra ha
    have hv : v ∈ (B ∪ T) \ A := mem_sdiff.mpr ⟨mem_union.mpr (Or.inl hb), ha⟩
    rw [← hBackwardEq] at hv
    change v ∈ (T \ A) ∪ (S ∩ B) at hv
    simp [hvs, hvt] at hv

/-- Every finite collection of full cubes of side dimension `t` has one
row in common when the ambient family's directed differences are bounded
by `t`. Its fixed part on every cube is the cube's given base. -/
theorem full_cubes_common_center {I : Type*} (indices : Finset I)
    (F : Set (Finset V)) (base support : I → Finset V) (t : ℕ)
    (hDifference : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ t)
    (hDisjoint : ∀ i ∈ indices, Disjoint (base i) (support i))
    (hCard : ∀ i ∈ indices, (support i).card = t)
    (hCube : ∀ i ∈ indices, ∀ J ⊆ support i, base i ∪ J ∈ F) :
    ∃ center : Finset V, ∀ i ∈ indices, center \ support i = base i ∧ center ∈ F := by
  let center := indices.biUnion base
  refine ⟨center, ?_⟩
  intro i hi
  have hBase (j : I) (hj : j ∈ indices) : base j ∈ F := by
    simpa using hCube j hj ∅ (empty_subset (support j))
  have hTop (j : I) (hj : j ∈ indices) : base j ∪ support j ∈ F :=
    hCube j hj _ (Subset.refl _)
  have hFixed : center \ support i = base i := by
    apply le_antisymm
    · intro v hv
      obtain ⟨hc, hvs⟩ := mem_sdiff.mp hv
      obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hc
      have hvT : v ∉ support j :=
        fun h => Finset.disjoint_left.mp (hDisjoint j hj) hvj h
      exact (outside_agreement_of_extremes (hDisjoint i hi) (hDisjoint j hj)
        (hCard i hi) (hCard j hj) (hDifference _ (hTop i hi) _ (hBase j hj))
        (hDifference _ (hTop j hj) _ (hBase i hi)) v hvs hvT).mpr hvj
    · intro v hv
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hi, hv⟩,
        fun h => Finset.disjoint_left.mp (hDisjoint i hi) hv h⟩
  refine ⟨hFixed, ?_⟩
  have hMember := hCube i hi (center ∩ support i) inter_subset_right
  rw [← hFixed, sdiff_union_inter] at hMember
  exact hMember

#print axioms outside_agreement_of_extremes
#print axioms full_cubes_common_center

end Erdos77.TopCubeCompatibility
