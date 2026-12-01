import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! Double counting common neighborhoods of ordered anchors sampled with replacement. -/

namespace Erdos77.AnchorCount

open scoped BigOperators Classical

variable {X Y : Type*}

/-- The greatest cardinality of a subset of `S` containing no member of `F`. -/
noncomputable def freeNumber (S : Finset X) (F : Finset (Finset X)) : ℕ :=
  (S.powerset.filter (fun U => ∀ C ∈ F, ¬ C ⊆ U)).sup Finset.card

private noncomputable def targetCount (B : Finset Y) (P : Y → Prop) : ℕ :=
  (B.filter P).card

/-- Number of targets incident to a specified source. -/
noncomputable def degree (R : X → Y → Prop) (B : Finset Y) (x : X) : ℕ :=
  targetCount B (R x)

/-- Number of targets incident to every point of a specified set. -/
noncomputable def codegree (R : X → Y → Prop) (B : Finset Y) (C : Finset X) : ℕ :=
  targetCount B (fun b => ∀ x ∈ C, R x b)

/-- Removing at most one point per contained member of `F` leaves an `F`-free set. -/
theorem deletion_bound (S U : Finset X) (F : Finset (Finset X)) (hU : U ⊆ S)
    (nonempty : ∀ C ∈ F, C.Nonempty) :
    U.card ≤ freeNumber S F + (F.filter (· ⊆ U)).card := by
  classical
  let contained := F.filter (· ⊆ U)
  have hasPoint (C : ↥contained) : C.val.Nonempty :=
    nonempty C.val (Finset.mem_filter.mp C.property).1
  let point (C : ↥contained) := (hasPoint C).choose
  let removed := contained.attach.image point
  have fewer : removed.card ≤ contained.card := by
    exact Finset.card_image_le.trans (Finset.card_attach (s := contained)).le
  have free : ∀ C ∈ F, ¬ C ⊆ U \ removed := by
    intro C hCF hsub
    have hC : C ∈ contained := Finset.mem_filter.mpr ⟨hCF, hsub.trans Finset.sdiff_subset⟩
    let c : ↥contained := ⟨C, hC⟩
    have hp : point c ∈ C := (hasPoint c).choose_spec
    have marked : point c ∈ removed :=
      Finset.mem_image.mpr ⟨c, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub hp)).2 marked
  have bound : (U \ removed).card ≤ freeNumber S F :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hU), free⟩)
  exact (Finset.card_le_card_sdiff_add_card (s := U) (t := removed)).trans
    (Nat.add_le_add bound fewer)

/-- Count ordered anchors with all entries satisfying `P`. A tuple may repeat a target. -/
private theorem count_tuples (B : Finset Y) (P : Y → Prop) (s : ℕ) :
    (∑ f : Fin s → ↥B, if ∀ i, P (f i) then 1 else 0 : ℕ) =
      targetCount B P ^ s := by
  classical
  let equiv : {f : Fin s → ↥B // ∀ i, P (f i)} ≃ (Fin s → ↥(B.filter P)) :=
    { toFun := fun f i => ⟨(f.val i).val, Finset.mem_filter.mpr ⟨(f.val i).property, f.property i⟩⟩
      invFun := fun g =>
        ⟨fun i => ⟨(g i).val, (Finset.mem_filter.mp (g i).property).1⟩,
          fun i => (Finset.mem_filter.mp (g i).property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  simpa [targetCount] using Fintype.card_congr equiv

/-- For arbitrary finite forbidden sets and any incidence relation, the sum of the degree powers
is bounded by the largest forbidden-set-free cardinality times the total number of anchor tuples,
plus the sum of the common-neighborhood powers. Source and target types may coincide. -/
theorem anchor_count (R : X → Y → Prop) (S : Finset X) (B : Finset Y)
    (F : Finset (Finset X)) (s : ℕ) (inside : ∀ C ∈ F, C ⊆ S)
    (nonempty : ∀ C ∈ F, C.Nonempty) :
    ∑ x ∈ S, degree R B x ^ s ≤
      freeNumber S F * B.card ^ s + ∑ C ∈ F, codegree R B C ^ s := by
  classical
  let U (f : Fin s → ↥B) := S.filter (fun x => ∀ i, R x (f i))
  have sources :
      ∑ x ∈ S, degree R B x ^ s = ∑ f : Fin s → ↥B, (U f).card := by
    simp_rw [degree, ← count_tuples B _ s]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    exact Finset.sum_boole _ _
  have members (f : Fin s → ↥B) (C : Finset X) (hC : C ∈ F) :
      C ⊆ U f ↔ ∀ i, ∀ x ∈ C, R x (f i) := by
    constructor
    · intro h i x hx
      exact (Finset.mem_filter.mp (h hx)).2 i
    · intro h x hx
      exact Finset.mem_filter.mpr ⟨inside C hC hx, fun i => h i x hx⟩
  have column (C : Finset X) (hC : C ∈ F) :
      (∑ f : Fin s → ↥B, if C ⊆ U f then 1 else 0 : ℕ) = codegree R B C ^ s := by
    refine Eq.trans ?_ (count_tuples B (fun b => ∀ x ∈ C, R x b) s)
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : C ⊆ U f
    · simp only [if_pos h, if_pos ((members f C hC).mp h)]
    · simp only [if_neg h, if_neg (fun h' => h ((members f C hC).mpr h'))]
  have forbidden :
      ∑ f : Fin s → ↥B, (F.filter (· ⊆ U f)).card = ∑ C ∈ F, codegree R B C ^ s := by
    calc
      _ = ∑ f : Fin s → ↥B, ∑ C ∈ F, (if C ⊆ U f then 1 else 0 : ℕ) := by
        exact Finset.sum_congr rfl fun f _ => Finset.card_filter _ _
      _ = ∑ C ∈ F, ∑ f : Fin s → ↥B, (if C ⊆ U f then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl column
  rw [sources, ← forbidden]
  calc
    _ ≤ ∑ f : Fin s → ↥B, (freeNumber S F + (F.filter (· ⊆ U f)).card) :=
      Finset.sum_le_sum fun f _ => deletion_bound S (U f) F (Finset.filter_subset _ _) nonempty
    _ = _ := by simp [Finset.sum_add_distrib, Nat.mul_comm]

/-- A moment above the threshold forces a member with more than `d` common targets. -/
theorem exists_large_codegree (R : X → Y → Prop) (S : Finset X) (B : Finset Y)
    (F : Finset (Finset X)) (s h d : ℕ) (inside : ∀ C ∈ F, C ⊆ S)
    (nonempty : ∀ C ∈ F, C.Nonempty) (free_bound : freeNumber S F ≤ h)
    (moment : h * B.card ^ s + F.card * d ^ s < ∑ x ∈ S, degree R B x ^ s) :
    ∃ C ∈ F, d < codegree R B C := by
  classical
  by_contra! small
  have sum_bound : ∑ C ∈ F, codegree R B C ^ s ≤ F.card * d ^ s := by
    calc
      _ ≤ ∑ _C ∈ F, d ^ s := Finset.sum_le_sum fun C hC => Nat.pow_le_pow_left (small C hC) s
      _ = _ := by simp
  exact moment.not_ge ((anchor_count R S B F s inside nonempty).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ free_bound) sum_bound))

#print axioms deletion_bound
#print axioms anchor_count
#print axioms exists_large_codegree

end Erdos77.AnchorCount
