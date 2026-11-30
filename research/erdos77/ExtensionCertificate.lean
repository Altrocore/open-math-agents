import ExactSignature

/-! Soundness of finite core clauses with disjoint bulk completions. -/

namespace Erdos77.ExtensionCertificate

open Erdos77.ExactSignature

/-- A core clause with its old monochromatic clique completions. -/
structure Clause {C B : Type} (old : Coloring (Sum C B)) (reference : B → Bool)
    (q : Nat) where
  color : Bool
  core : List C
  completions : List (List B)
  disjoint : completions.Pairwise (fun U V => ∀ x ∈ U, x ∉ V)
  oldClique : ∀ U ∈ completions, (core.map Sum.inl ++ U.map Sum.inr).length = q ∧
    Clique old color (core.map Sum.inl ++ U.map Sum.inr)
  matchesReference : ∀ U ∈ completions, ∀ x ∈ U, reference x = color

private theorem count_hit {B : Type} [DecidableEq B] {completions : List (List B)}
    (disjoint : completions.Pairwise (fun U V => ∀ x ∈ U, x ∉ V))
    (errors : List B)
    (hits : ∀ U ∈ completions, ∃ x ∈ U, x ∈ errors) :
    completions.length ≤ errors.length := by
  induction completions generalizing errors with
  | nil => simp
  | cons U rest ih =>
    obtain ⟨separate, tail⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨x, hxU, hxE⟩ := hits U (by simp)
    have restHits : ∀ V ∈ rest, ∃ y ∈ V, y ∈ errors.erase x := by
      intro V hv
      obtain ⟨y, hyV, hyE⟩ := hits V (List.mem_cons_of_mem _ hv)
      have hne : y ≠ x := fun he => separate V hv x hxU (he ▸ hyV)
      exact ⟨y, hyV, (List.mem_erase_of_ne hne).mpr hyE⟩
    have hlength := ih tail (errors.erase x) restHits
    have he := List.length_erase_of_mem hxE
    have hp : 0 < errors.length := List.length_pos_of_mem hxE
    simp only [List.length_cons]
    omega

/-- Fewer errors than disjoint completions leave at least one completion intact. -/
theorem exists_untouched {B : Type} [DecidableEq B] {completions : List (List B)}
    (disjoint : completions.Pairwise (fun U V => ∀ x ∈ U, x ∉ V))
    (errors : List B) (few : errors.length < completions.length) :
    ∃ U ∈ completions, ∀ x ∈ U, x ∉ errors := by
  classical
  apply Classical.byContradiction
  intro hn
  have hit : ∀ U ∈ completions, ∃ x ∈ U, x ∈ errors := by
    intro U hU
    apply Classical.byContradiction
    intro hm
    apply hn
    refine ⟨U, hU, ?_⟩
    intro x hx he
    exact hm ⟨x, hx, he⟩
  exact (Nat.not_lt_of_ge (count_hit disjoint errors hit)) few

private theorem append_apex {V : Type} {old : Coloring V} {c : Bool} {xs : List V}
    (star : V → Bool) (hc : Clique old c xs) (same : ∀ v ∈ xs, star v = c) :
    Clique (insert old star) c (none :: xs.map some) := by
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨by simp, ?_⟩
    exact List.Pairwise.map some (fun _ _ ne eq => ne (Option.some.inj eq)) hc.nodup
  · intro u hu v hv ne
    rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with rfl | hv
    · exact (ne rfl).elim
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact same x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      exact same x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact hc.mono x hx y hy (fun he => ne (congrArg some he))

/-- A matching clause with at least d+1 pairwise bulk-disjoint completions
forces a new monochromatic clique despite any d listed bulk errors. -/
theorem Clause.forces_extension {C B : Type} [DecidableEq B]
    {old : Coloring (Sum C B)} {reference : B → Bool} {q d : Nat}
    (clause : Clause old reference q) (coreStar : C → Bool) (bulkStar : B → Bool)
    (matched : ∀ x ∈ clause.core, coreStar x = clause.color)
    (enough : d + 1 ≤ clause.completions.length) (errors : List B)
    (few : errors.length ≤ d) (unchanged : ∀ x, x ∉ errors → bulkStar x = reference x) :
    HasClique (insert old (Sum.elim coreStar bulkStar)) clause.color (q + 1) := by
  obtain ⟨U, hU, clear⟩ := exists_untouched clause.disjoint errors (by omega)
  obtain ⟨hl, hc⟩ := clause.oldClique U hU
  let xs := clause.core.map Sum.inl ++ U.map Sum.inr
  have hs : ∀ v ∈ xs, Sum.elim coreStar bulkStar v = clause.color := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact matched x hx
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      exact (unchanged x (clear x hx)).trans (clause.matchesReference U hU x hx)
  have hxlen : xs.length = q := hl
  exact ⟨none :: xs.map some, by simp only [List.length_cons, List.length_map, hxlen],
    append_apex _ hc hs⟩

/-- A finite certificate covering every core star forces a monochromatic
(q+1)-clique for every bulk star at Hamming distance at most d from the
reference. The old clique checks and the core-clause coverage are hypotheses. -/
theorem certificate_sound {C : Type} {n q d : Nat} {old : Coloring (Sum C (Fin n))}
    {reference : Fin n → Bool} (clauses : List (Clause old reference q))
    (covers : ∀ coreStar : C → Bool, ∃ clause ∈ clauses,
      d + 1 ≤ clause.completions.length ∧ ∀ x ∈ clause.core, coreStar x = clause.color)
    (coreStar : C → Bool) (bulkStar : Fin n → Bool)
    (radius : ((List.finRange n).filter fun x => !(bulkStar x == reference x)).length ≤ d) :
    ∃ c, HasClique (insert old (Sum.elim coreStar bulkStar)) c (q + 1) := by
  let errors := (List.finRange n).filter fun x => !(bulkStar x == reference x)
  obtain ⟨clause, _, enough, matched⟩ := covers coreStar
  refine ⟨clause.color, clause.forces_extension coreStar bulkStar matched enough errors radius ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro hne
  apply hx
  exact List.mem_filter.mpr ⟨by simp, by simpa using hne⟩

end Erdos77.ExtensionCertificate
