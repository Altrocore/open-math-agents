import CliqueIncidence

/-! Deleting edges to destroy every smaller clique inside a family of larger cliques. -/

namespace Erdos77.CliqueDeletion

/-- An edit is stored as its two endpoints in either orientation. -/
def internal {V : Type} [DecidableEq V] (vertices : List V) (edge : V × V) : Bool :=
  decide (edge.1 ∈ vertices ∧ edge.2 ∈ vertices)

/-- Every choice of k distinct vertices of this clique contains an edited edge. -/
def HitsEveryKSubset {V : Type} (vertices : List V) (k : Nat) (edits : List (V × V)) : Prop :=
  ∀ chosen : List V, chosen ⊆ vertices → chosen.Nodup → chosen.length = k →
    ∃ edge ∈ edits, edge.1 ∈ chosen ∧ edge.2 ∈ chosen

/-- Choosing one endpoint per internal edit leaves an untouched subset of the clique.
Consequently a clique of order ℓ needs at least ℓ − k + 1 internal edits. -/
theorem edits_per_clique {V : Type} [DecidableEq V] (vertices : List V) (edits : List (V × V))
    (k : Nat) (_positive : 0 < k) (fits : k ≤ vertices.length) (distinct : vertices.Nodup)
    (hits : HitsEveryKSubset vertices k edits) :
    vertices.length - k + 1 ≤ (edits.filter (internal vertices)).length := by
  let inside := edits.filter (internal vertices)
  let endpoints := inside.map Prod.fst
  let marked : V → Bool := fun v => decide (v ∈ endpoints)
  let removed := vertices.filter marked
  let spared := vertices.filter (fun v => !marked v)
  have removedSub : removed ⊆ endpoints := by
    intro v hv
    simpa [marked] using (List.mem_filter.mp hv).2
  have removedBound : removed.length ≤ inside.length := by
    have nd : removed.Nodup := distinct.sublist List.filter_sublist
    simpa [endpoints] using nd.length_le_of_subset removedSub
  have partition : vertices.length = removed.length + spared.length := by
    simpa [removed, spared, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP marked (l := vertices))
  have tooSmall : spared.length < k := by
    apply Decidable.byContradiction
    intro enough
    have sub : spared.take k ⊆ vertices := by
      intro v hv
      exact List.filter_sublist.subset ((List.take_sublist k spared).subset hv)
    have nd : (spared.take k).Nodup :=
      (distinct.sublist List.filter_sublist).sublist (List.take_sublist k spared)
    have size : (spared.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ spared.length)]
    obtain ⟨edge, he, hleft, hright⟩ := hits (spared.take k) sub nd size
    have heInside : edge ∈ inside :=
      List.mem_filter.mpr ⟨he, by simpa [internal] using And.intro (sub hleft) (sub hright)⟩
    have firstMarked : edge.1 ∈ endpoints := List.mem_map.mpr ⟨edge, heInside, rfl⟩
    have firstSpared : edge.1 ∈ spared := (List.take_sublist k spared).subset hleft
    simpa [marked, firstMarked] using (List.mem_filter.mp firstSpared).2
  change vertices.length - k + 1 ≤ inside.length
  omega

private def withMultiplicity {R : Type} (rows : List R) (weight : R → Nat) : List R :=
  rows.flatMap (fun r => List.replicate (weight r) r)

private theorem weightedCount {R : Type} (rows : List R) (weight : R → Nat) (p : R → Bool) :
    ((withMultiplicity rows weight).filter p).length = ((rows.filter p).map weight).sum := by
  induction rows with
  | nil => simp [withMultiplicity]
  | cons r rs ih =>
    cases hp : p r <;> simp_all [withMultiplicity, List.filter_append]

/-- Each retained ℓ-clique has a natural multiplicity. Its contribution to every
incident edge's load is its multiplicity. All listed edits together must support
at least ℓ − k + 1 incidences per copy of a retained clique. -/
theorem weighted_clique_deletion_bound {R V : Type} [DecidableEq V]
    (rows : List R) (vertices : R → List V) (weight : R → Nat) (edits : List (V × V))
    (k ℓ maxLoad : Nat) (positive : 0 < k) (fits : k ≤ ℓ)
    (size : ∀ r ∈ rows, (vertices r).length = ℓ)
    (distinct : ∀ r ∈ rows, (vertices r).Nodup)
    (hits : ∀ r ∈ rows, HitsEveryKSubset (vertices r) k edits)
    (load : ∀ e ∈ edits,
      ((rows.filter (fun r => internal (vertices r) e)).map weight).sum ≤ maxLoad) :
    (rows.map weight).sum * (ℓ - k + 1) ≤ edits.length * maxLoad := by
  have member {r : R} (hr : r ∈ withMultiplicity rows weight) : r ∈ rows := by
    obtain ⟨s, hs, hsr⟩ := List.mem_flatMap.mp hr
    exact (List.eq_of_mem_replicate hsr) ▸ hs
  have count : (withMultiplicity rows weight).length = (rows.map weight).sum := by
    have allRows (xs : List R) : xs.filter (fun _ => true) = xs :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simpa only [allRows] using weightedCount rows weight (fun _ => true)
  rw [← count]
  apply Erdos77.CliqueIncidence.atLeast_mul_le_atMost _ _ (fun r e => internal (vertices r) e)
  · intro r hr
    have h := member hr
    simpa [size r h] using edits_per_clique (vertices r) edits k positive
      (by simpa [size r h] using fits) (distinct r h) (hits r h)
  · intro e he
    rw [weightedCount]
    exact load e he

end Erdos77.CliqueDeletion
