import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! Clique rank is additive along a monochromatic clique of modules.
The frontier counting statement isolates the finite counting step in the
prime-core argument from the construction of a modular decomposition. -/

open scoped BigOperators Classical

namespace Erdos77.PrimeCoreBounds

variable {V I : Type*} {G : SimpleGraph V} {Q : SimpleGraph I}

/-- A clique in a quotient lifts to the union of chosen cliques in its modules.
The selected module cliques need not have the same size. -/
theorem quotient_clique_union (J : Finset I) (C : I → Finset V)
    (clique : Q.IsClique (J : Set I))
    (disjoint : (J : Set I).PairwiseDisjoint C)
    (within : ∀ i ∈ J, G.IsClique (C i : Set V))
    (across : ∀ i ∈ J, ∀ j ∈ J, Q.Adj i j →
      ∀ x ∈ C i, ∀ y ∈ C j, G.Adj x y) :
    G.IsNClique (∑ i ∈ J, (C i).card) (J.biUnion C) := by
  refine ⟨?_, Finset.card_biUnion disjoint⟩
  intro x hx y hy diff
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
  by_cases eq : i = j
  · subst j
    exact within i hi hxi hyj diff
  · exact across i hi j hj (clique hi hj eq) x hxi y hyj

/-- The sum of selected monochromatic clique ranks is bounded by the host cap. -/
theorem sum_module_clique_ranks_le {r : ℕ}
    (cap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    (J : Finset I) (C : I → Finset V)
    (clique : Q.IsClique (J : Set I))
    (disjoint : (J : Set I).PairwiseDisjoint C)
    (within : ∀ i ∈ J, G.IsClique (C i : Set V))
    (across : ∀ i ∈ J, ∀ j ∈ J, Q.Adj i j →
      ∀ x ∈ C i, ∀ y ∈ C j, G.Adj x y) :
    (∑ i ∈ J, (C i).card) ≤ r := by
  have h := quotient_clique_union J C clique disjoint within across
  simpa only [h.card_eq] using cap _ h.isClique

/-- If each chosen module supplies a clique of size at least `d`, the
same-color clique number on those quotient vertices is at most `r / d`. -/
theorem rich_quotient_cap {r d : ℕ} (hd : 0 < d)
    (cap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    (J : Finset I) (C : I → Finset V)
    (clique : Q.IsClique (J : Set I))
    (disjoint : (J : Set I).PairwiseDisjoint C)
    (within : ∀ i ∈ J, G.IsClique (C i : Set V))
    (across : ∀ i ∈ J, ∀ j ∈ J, Q.Adj i j →
      ∀ x ∈ C i, ∀ y ∈ C j, G.Adj x y)
    (rich : ∀ i ∈ J, d ≤ (C i).card) :
    J.card ≤ r / d := by
  apply (Nat.le_div_iff_mul_le hd).2
  calc
    J.card * d = ∑ _i ∈ J, d := by simp
    _ ≤ ∑ i ∈ J, (C i).card := Finset.sum_le_sum rich
    _ ≤ r := sum_module_clique_ranks_le cap J C clique disjoint within across

/-- Descending to a child joined in one color to a sibling clique consumes
at least the number of siblings in the parent cap of that color. -/
theorem descendant_rank_cost {r : ℕ}
    (cap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    {J : Finset I} {i : I} (hi : i ∉ J) (C : I → Finset V)
    (clique : Q.IsClique (J : Set I))
    (joined : ∀ j ∈ J, Q.Adj i j)
    (nonempty : ∀ j ∈ J, (C j).Nonempty)
    (disjoint : ((insert i J : Finset I) : Set I).PairwiseDisjoint C)
    (within : ∀ j ∈ insert i J, G.IsClique (C j : Set V))
    (across : ∀ j ∈ insert i J, ∀ l ∈ insert i J, Q.Adj j l →
      ∀ x ∈ C j, ∀ y ∈ C l, G.Adj x y) :
    (C i).card + J.card ≤ r := by
  have hJoined : Q.IsClique ((insert i J : Finset I) : Set I) := by
    rw [Finset.coe_insert]
    exact clique.insert fun j hj _ => joined j hj
  have bound := sum_module_clique_ranks_le cap (insert i J) C
    hJoined disjoint within across
  rw [Finset.sum_insert hi] at bound
  have card_le : J.card ≤ ∑ j ∈ J, (C j).card := by
    simpa using (Finset.sum_le_sum fun j hj => Finset.card_pos.mpr (nonempty j hj) :
      (∑ _j ∈ J, (1 : ℕ)) ≤ ∑ j ∈ J, (C j).card)
  omega

/-- Along a path, the total charges and terminal rank fit within the
initial rank budget. The rank can be the sum of both color caps. -/
theorem path_rank_budget (rank charge : ℕ → ℕ) (length : ℕ)
    (step : ∀ i < length, rank (i + 1) + charge i ≤ rank i) :
    rank length + (∑ i ∈ Finset.range length, charge i) ≤ rank 0 := by
  induction length with
  | zero => simp
  | succ length ih =>
      have prior := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      rw [Finset.sum_range_succ]
      have last := step length (Nat.lt_succ_self length)
      omega

/-- In particular, the number of expensive descents is controlled by
the initial rank budget divided by the guaranteed cost of each descent. -/
theorem expensive_descents_bound (rank charge : ℕ → ℕ) (length d : ℕ) (hd : 0 < d)
    (step : ∀ i < length, rank (i + 1) + charge i ≤ rank i) :
    ((Finset.range length).filter fun i => d ≤ charge i).card ≤ rank 0 / d := by
  apply (Nat.le_div_iff_mul_le hd).2
  let marked := (Finset.range length).filter fun i => d ≤ charge i
  change marked.card * d ≤ rank 0
  calc
    marked.card * d = ∑ _i ∈ marked, d := by simp
    _ ≤ ∑ i ∈ marked, charge i :=
      Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i ∈ Finset.range length, charge i :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ rank 0 := by
      have h := path_rank_budget rank charge length step
      omega

/-- If the frontier has total order `n`, low-arity or intermediate-size
children cost at most `loss` per parent, and the remaining children each
have size at most `B`, a bound on the number of high-arity parents gives
an explicit lower bound on the greatest arity. -/
theorem frontier_bound {P : Type*} (parents high : Finset P)
    (high_subset : high ⊆ parents)
    (exceptional small arity : P → ℕ) {n loss B L A : ℕ}
    (total : n ≤ ∑ p ∈ parents, (exceptional p + small p))
    (exceptional_bound : ∀ p ∈ parents, exceptional p ≤ loss)
    (supported : ∀ p ∈ parents, p ∉ high → small p = 0)
    (small_bound : ∀ p ∈ high, small p ≤ B * arity p)
    (high_count : high.card ≤ L)
    (arity_bound : ∀ p ∈ high, arity p ≤ A) :
    n ≤ parents.card * loss + L * (B * A) := by
  have he : (∑ p ∈ parents, exceptional p) ≤ parents.card * loss := by
    simpa using (Finset.sum_le_sum exceptional_bound :
      (∑ p ∈ parents, exceptional p) ≤ ∑ _p ∈ parents, loss)
  have hs : (∑ p ∈ parents, small p) ≤ L * (B * A) := by
    rw [← Finset.sum_subset high_subset supported]
    calc
      (∑ p ∈ high, small p) ≤ ∑ _p ∈ high, B * A :=
        Finset.sum_le_sum fun p hp =>
          (small_bound p hp).trans (Nat.mul_le_mul_left B (arity_bound p hp))
      _ = high.card * (B * A) := by simp
      _ ≤ L * (B * A) := Nat.mul_le_mul_right _ high_count
  rw [Finset.sum_add_distrib] at total
  omega

/-- Two disjoint cliques joined completely in one color have total size
bounded by the host cap in that color. -/
theorem joined_cliques_card_le {r : ℕ}
    (cap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    {C D : Finset V} (disjoint : Disjoint C D)
    (cliqueC : G.IsClique (C : Set V)) (cliqueD : G.IsClique (D : Set V))
    (joined : ∀ x ∈ C, ∀ y ∈ D, G.Adj x y) :
    C.card + D.card ≤ r := by
  have unionClique : G.IsClique ((C ∪ D : Finset V) : Set V) := by
    intro x hx y hy diff
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact cliqueC hx hy diff
    · exact joined x hx y hy
    · exact (joined y hy x hx).symm
    · exact cliqueD hx hy diff
  simpa only [Finset.card_union_of_disjoint disjoint] using cap _ unionClique

/-- An outside class joined to a module in one color cannot contain an
`h`-clique in that color when the module already contains one and `2h > r`. -/
theorem no_same_color_clique_outside {r h : ℕ} (sum_gt : r < h + h)
    (cap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    {M O C : Finset V} (disjoint : Disjoint M O)
    (inside : C ⊆ M) (top : G.IsNClique h C)
    (joined : ∀ x ∈ M, ∀ y ∈ O, G.Adj x y) :
    ∀ D : Finset V, D ⊆ O → ¬ G.IsNClique h D := by
  intro D outside other
  have hCD : Disjoint C D := disjoint.mono inside outside
  have bound := joined_cliques_card_le cap hCD top.isClique other.isClique
    (fun x hx y hy => joined x (inside hx) y (outside hy))
  rw [top.card_eq, other.card_eq] at bound
  omega

/-- If a module contains an `h`-clique in both colors, at most `2(D-1)`
vertices lie outside it. Here `D` is any forcing order for the two indicated
off-diagonal alternatives in the host. -/
theorem module_outside_bound {r h D : ℕ} (sum_gt : r < h + h)
    (redCap : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ r)
    (blueCap : ∀ A : Finset V, Gᶜ.IsClique (A : Set V) → A.card ≤ r)
    {M O R B : Finset V} (disjoint : Disjoint M O)
    (redOutside : R ⊆ O) (blueOutside : B ⊆ O) (covers : O ⊆ R ∪ B)
    (redJoined : ∀ x ∈ M, ∀ y ∈ R, G.Adj x y)
    (blueJoined : ∀ x ∈ M, ∀ y ∈ B, Gᶜ.Adj x y)
    (redInside : ∃ C : Finset V, C ⊆ M ∧ G.IsNClique h C)
    (blueInside : ∃ C : Finset V, C ⊆ M ∧ Gᶜ.IsNClique h C)
    (redForces : D ≤ R.card →
      (∃ C : Finset V, C ⊆ R ∧ G.IsNClique h C) ∨
      (∃ C : Finset V, Gᶜ.IsNClique (r + 1) C))
    (blueForces : D ≤ B.card →
      (∃ C : Finset V, C ⊆ B ∧ Gᶜ.IsNClique h C) ∨
      (∃ C : Finset V, G.IsNClique (r + 1) C)) :
    O.card ≤ 2 * (D - 1) := by
  obtain ⟨C, hCM, topC⟩ := redInside
  obtain ⟨E, hEM, topE⟩ := blueInside
  have smallR : R.card < D := by
    by_contra! large
    rcases redForces large with ⟨A, hAR, topA⟩ | ⟨A, topA⟩
    · exact no_same_color_clique_outside sum_gt redCap
        (disjoint.mono_right redOutside) hCM topC redJoined A hAR topA
    · have bound := blueCap A topA.isClique
      rw [topA.card_eq] at bound
      omega
  have smallB : B.card < D := by
    by_contra! large
    rcases blueForces large with ⟨A, hAB, topA⟩ | ⟨A, topA⟩
    · exact no_same_color_clique_outside sum_gt blueCap
        (disjoint.mono_right blueOutside) hEM topE blueJoined A hAB topA
    · have bound := redCap A topA.isClique
      rw [topA.card_eq] at bound
      omega
  have bound := (Finset.card_le_card covers).trans (Finset.card_union_le R B)
  omega

/-- Two copies of the same red graph with every cross edge red. -/
def redJoinCopies (G : SimpleGraph V) : SimpleGraph (Bool × V) where
  Adj x y := x.1 ≠ y.1 ∨ G.Adj x.2 y.2
  symm := by
    constructor
    intro x y h
    exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  loopless := by
    constructor
    intro x h
    exact h.elim (fun h => h rfl) (fun h => h.ne rfl)

private theorem card_image_snd_eq {C : Finset (Bool × V)} {b : Bool}
    (same : ∀ x ∈ C, x.1 = b) :
    (C.image Prod.snd).card = C.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact Prod.ext ((same x hx).trans (same y hy).symm) h

/-- The red cap of the red join is at most twice the red cap of a copy. -/
theorem redJoinCopies_red_cap {r : ℕ}
    (cap : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ r)
    (C : Finset (Bool × V)) (clique : (redJoinCopies G).IsClique (C : Set _)) :
    C.card ≤ r + r := by
  have side (b : Bool) : (C.filter fun x => x.1 = b).card ≤ r := by
    let S := C.filter fun x => x.1 = b
    have same (x : Bool × V) (hx : x ∈ S) := (Finset.mem_filter.mp hx).2
    have projected : G.IsClique ((S.image Prod.snd : Finset V) : Set V) := by
      intro u hu v hv diff
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      have edge := clique (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        (fun h => diff (congrArg Prod.snd h))
      exact edge.resolve_left (fun h => h ((same x hx).trans (same y hy).symm))
    rw [← card_image_snd_eq same]
    exact cap _ projected
  have count := Finset.card_filter_add_card_filter_not (s := C) (p := fun x => x.1 = false)
  have part : (C.filter fun x => ¬ x.1 = false) = C.filter fun x => x.1 = true := by
    ext x
    cases x.1 <;> simp
  rw [part] at count
  have low := side false
  have high := side true
  omega

/-- A blue clique stays within one copy, so the blue cap is unchanged. -/
theorem redJoinCopies_blue_cap {s : ℕ}
    (cap : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → C.card ≤ s)
    (C : Finset (Bool × V)) (clique : (redJoinCopies G)ᶜ.IsClique (C : Set _)) :
    C.card ≤ s := by
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have same (x : Bool × V) (hx : x ∈ C) : x.1 = v.1 := by
    by_contra diff
    have edge := clique hx hv (fun h => diff (congrArg Prod.fst h))
    exact ((SimpleGraph.compl_adj _ _ _).1 edge).2 (Or.inl diff)
  have projected : Gᶜ.IsClique ((C.image Prod.snd : Finset V) : Set V) := by
    intro u hu v hv diff
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have edge := clique hx hy (fun h => diff (congrArg Prod.snd h))
    exact (SimpleGraph.compl_adj _ _ _).2 ⟨diff, fun h => ((SimpleGraph.compl_adj _ _ _).1 edge).2 (Or.inr h)⟩
  rw [← card_image_snd_eq same]
  exact cap _ projected

/-- The induced graph on `C` contains a proper nontrivial module. -/
def HasProperModule (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ A : Finset V, A ⊆ C ∧ 2 ≤ A.card ∧ A.card < C.card ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ C, z ∉ A → (G.Adj x z ↔ G.Adj y z)

/-- When a retained set meets the other copy, any side with two retained
vertices is a proper nontrivial module of the induced coloring. -/
theorem redJoinCopies_side_module (C : Finset (Bool × V)) (b : Bool)
    (two : 2 ≤ (C.filter fun x => x.1 = b).card)
    (other : ∃ z ∈ C, z.1 ≠ b) :
    HasProperModule (redJoinCopies G) C := by
  let A := C.filter fun x => x.1 = b
  have sub : A ⊆ C := Finset.filter_subset _ _
  obtain ⟨z, hz, hb⟩ := other
  have strict : A ⊂ C :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => by
      have hzA : z ∈ A := by rw [eq]; exact hz
      exact hb (Finset.mem_filter.mp hzA).2⟩
  refine ⟨A, sub, two, Finset.card_lt_card strict, ?_⟩
  intro x hx y hy u hu huA
  have diff : u.1 ≠ b := fun e => huA (Finset.mem_filter.mpr ⟨hu, e⟩)
  have xdiff : x.1 ≠ u.1 := fun e => diff (e.symm.trans (Finset.mem_filter.mp hx).2)
  have ydiff : y.1 ≠ u.1 := fun e => diff (e.symm.trans (Finset.mem_filter.mp hy).2)
  exact ⟨fun _ => Or.inl ydiff, fun _ => Or.inl xdiff⟩

/-- A prime subset of the red join has at most the order of one copy,
provided that one copy has at least two vertices. -/
theorem redJoinCopies_prime_card_le [Fintype V] (G : SimpleGraph V) (large : 2 ≤ Fintype.card V)
    (C : Finset (Bool × V)) (prime : ¬ HasProperModule (redJoinCopies G) C) :
    C.card ≤ Fintype.card V := by
  by_cases sides : ∃ b : Bool, ∀ x ∈ C, x.1 = b
  · obtain ⟨b, hb⟩ := sides
    rw [← card_image_snd_eq hb]
    exact Finset.card_le_univ _
  · have other (b : Bool) : ∃ z ∈ C, z.1 ≠ b := by
      by_contra! all
      exact sides ⟨b, all⟩
    have small (b : Bool) : (C.filter fun x => x.1 = b).card < 2 :=
      lt_of_not_ge fun two => prime (redJoinCopies_side_module C b two (other b))
    have count := Finset.card_filter_add_card_filter_not (s := C) (p := fun x => x.1 = false)
    have part : (C.filter fun x => ¬ x.1 = false) = C.filter fun x => x.1 = true := by
      ext x
      cases x.1 <;> simp
    rw [part] at count
    have low := small false
    have high := small true
    omega

/-- The two-copy construction at diagonal cap `k` requires deleting at
least one full copy to obtain an induced graph with no proper module. -/
theorem redJoinCopies_lower_example [Fintype V] {r k : ℕ}
    (large : 2 ≤ Fintype.card V) (double : r + r ≤ k)
    (red : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ r)
    (blue : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → C.card ≤ k) :
    (∀ C : Finset (Bool × V), (redJoinCopies G).IsClique (C : Set _) → C.card ≤ k) ∧
    (∀ C : Finset (Bool × V), (redJoinCopies G)ᶜ.IsClique (C : Set _) → C.card ≤ k) ∧
    (∀ C : Finset (Bool × V), ¬ HasProperModule (redJoinCopies G) C →
      Fintype.card V ≤ Fintype.card (Bool × V) - C.card) := by
  refine ⟨fun C clique => (redJoinCopies_red_cap red C clique).trans double,
    redJoinCopies_blue_cap blue, ?_⟩
  intro C prime
  have small := redJoinCopies_prime_card_le G large C prime
  have size : Fintype.card (Bool × V) = 2 * Fintype.card V := by simp
  omega

#print axioms redJoinCopies_lower_example
#print axioms redJoinCopies_red_cap
#print axioms redJoinCopies_blue_cap
#print axioms redJoinCopies_side_module
#print axioms redJoinCopies_prime_card_le
#print axioms joined_cliques_card_le
#print axioms no_same_color_clique_outside
#print axioms module_outside_bound
#print axioms quotient_clique_union
#print axioms sum_module_clique_ranks_le
#print axioms rich_quotient_cap
#print axioms descendant_rank_cost
#print axioms path_rank_budget
#print axioms expensive_descents_bound
#print axioms frontier_bound

end Erdos77.PrimeCoreBounds
