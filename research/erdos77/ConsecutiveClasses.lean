import MaximalSignature

/-! Exact signature classes at consecutive Ramsey clique sizes. -/

namespace Erdos77.ConsecutiveClasses

open Erdos77.ExactSignature
open Erdos77.MaximalSignature (anchorClique)

/-- The exterior vertices whose links agree with a particular template. -/
noncomputable def signatureClass {m n : Nat} (template : Fin m → Bool)
    (link : Fin m → Fin n → Bool) : List (Fin n) := by
  classical
  exact (List.finRange n).filter fun y => decide (∀ x, link x y = template x)

private theorem mem_signatureClass {m n : Nat} {template : Fin m → Bool}
    {link : Fin m → Fin n → Bool} {y : Fin n} :
    y ∈ signatureClass template link ↔ ∀ x, link x y = template x := by
  classical
  simp [signatureClass]

private theorem signatureClass_nodup {m n : Nat} (template : Fin m → Bool)
    (link : Fin m → Fin n → Bool) : (signatureClass template link).Nodup :=
  List.Pairwise.sublist List.filter_sublist (List.nodup_finRange n)

private theorem glue {V W : Type} {G : Coloring V} {H : Coloring W}
    {link : V → W → Bool} {c : Bool} {xs : List V} {ys : List W}
    (hx : Clique G c xs) (hy : Clique H c ys)
    (same : ∀ x ∈ xs, ∀ y ∈ ys, link x y = c) :
    Clique (join G H link) c (xs.map Sum.inl ++ ys.map Sum.inr) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ ne eq => ne (Sum.inl.inj eq)) hx.nodup,
      List.Pairwise.map _ (fun _ _ ne eq => ne (Sum.inr.inj eq)) hy.nodup, ?_⟩
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp
  · intro x hx' y hy' ne
    rcases List.mem_append.mp hx' with hx' | hx' <;>
      rcases List.mem_append.mp hy' with hy' | hy' <;>
      obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp hx' <;>
      obtain ⟨y, hym, rfl⟩ := List.mem_map.mp hy'
    · exact hx.mono _ hxm _ hym (fun eq => ne (congrArg Sum.inl eq))
    · exact same _ hxm _ hym
    · exact same _ hym _ hxm
    · exact hy.mono _ hxm _ hym (fun eq => ne (congrArg Sum.inr eq))

/-- A signature class is monochromatic in the exterior graph. -/
theorem signatureClass_clique {m n k : Nat} {G : Coloring (Fin m)}
    (H : Coloring (Fin n)) (link : Fin m → Fin n → Bool) (template : Fin m → Bool)
    (seedAvoid : ∀ c, ¬ HasClique G c k)
    (maximal : ∀ y, ∃ c, HasClique (insert G (fun x => link x y)) c k)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + 1)) :
    ∃ c, Clique H c (signatureClass template link) := by
  classical
  let rows := signatureClass template link
  change ∃ c, Clique H c rows
  by_cases empty : rows = []
  · exact ⟨false, by rw [empty]; constructor <;> simp⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨c, xs, hsize, hx, hmatch⟩ :=
    anchorClique (fun x => link x a) seedAvoid (maximal a)
  refine ⟨!c, signatureClass_nodup template link, ?_⟩
  intro y hy z hz ne
  have hnot : H.edge y z ≠ c := by
    intro he
    have hc : Clique H c [y, z] := by
      constructor
      · simp [ne]
      · intro u hu v hv hne
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (hne rfl).elim
        · exact he
        · exact (H.symm _ _).trans he
        · exact (hne rfl).elim
    apply avoidHost c
    refine ⟨xs.map Sum.inl ++ [y, z].map Sum.inr, ?_, glue hx hc ?_⟩
    · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · intro x hxs w hw
      have hm : w ∈ rows := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with rfl | rfl <;> assumption
      exact (mem_signatureClass.mp hm x).trans
        ((mem_signatureClass.mp ha x).symm.trans (hmatch x hxs))
  cases hb : H.edge y z <;> cases c <;> simp_all

/-- Classes have at most k vertices. A class of size k has a constant signature
opposite to its own clique color. -/
theorem signatureClass_size {m n k : Nat} {G : Coloring (Fin m)}
    (H : Coloring (Fin n)) (link : Fin m → Fin n → Bool) (template : Fin m → Bool)
    (seedAvoid : ∀ c, ¬ HasClique G c k)
    (maximal : ∀ y, ∃ c, HasClique (insert G (fun x => link x y)) c k)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + 1)) :
    (signatureClass template link).length ≤ k ∧
      ((signatureClass template link).length = k →
        ∃ c, Clique H c (signatureClass template link) ∧ ∀ x, template x = !c) := by
  obtain ⟨c, hc⟩ := signatureClass_clique H link template seedAvoid maximal avoidHost
  let rows := signatureClass template link
  change rows.length ≤ k ∧ (rows.length = k → ∃ c, Clique H c rows ∧ ∀ x, template x = !c)
  constructor
  · apply Classical.byContradiction
    intro hn
    have hb : k + 1 ≤ rows.length := by omega
    have hs := List.take_sublist (k + 1) rows
    have hsub : Clique H c (rows.take (k + 1)) :=
      ⟨List.Pairwise.sublist hs hc.nodup,
        fun u hu v hv ne => hc.mono u (hs.subset hu) v (hs.subset hv) ne⟩
    have hnil : Clique G c [] := ⟨by simp, by simp⟩
    apply avoidHost c
    refine ⟨[].map Sum.inl ++ (rows.take (k + 1)).map Sum.inr, ?_, glue hnil hsub (by simp)⟩
    simp [Nat.min_eq_left hb]
  · intro he
    refine ⟨c, hc, ?_⟩
    intro x
    have hn : template x ≠ c := by
      intro hcolor
      have hx : Clique G c [x] := by
        constructor
        · simp
        · intro u hu v hv ne
          simp at hu hv
          exact (ne (hu.trans hv.symm)).elim
      apply avoidHost c
      refine ⟨[x].map Sum.inl ++ rows.map Sum.inr, ?_, glue hx hc ?_⟩
      · simp [he]
      · intro v hv y hy
        simp at hv
        subst v
        exact (mem_signatureClass.mp hy x).trans hcolor
    cases hb : template x <;> cases c <;> simp_all

private theorem sum_atMostTop {V : Type} (xs : List V) (f : V → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) :
    (xs.map f).sum ≤ (k - 1) * xs.length + (xs.filter fun x => decide (f x = k)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    by_cases he : f x = k <;> simp [he, Nat.mul_succ] <;> omega

/-- If Q distinct templates cover the exterior, its order is at most
(k−1)Q+2. A covering list may also contain unrealized templates. -/
theorem exterior_le_classes {m n k : Nat} {G : Coloring (Fin m)}
    (H : Coloring (Fin n)) (link : Fin m → Fin n → Bool)
    (templates : List (Fin m → Bool)) (distinct : templates.Nodup)
    (covers : ∀ y, (fun x => link x y) ∈ templates)
    (seedAvoid : ∀ c, ¬ HasClique G c k)
    (maximal : ∀ y, ∃ c, HasClique (insert G (fun x => link x y)) c k)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + 1)) :
    n ≤ (k - 1) * templates.length + 2 := by
  let size := fun template => (signatureClass template link).length
  let top := templates.filter fun template => decide (size template = k)
  have htop : top.length ≤ 2 := by
    let constants : List (Fin m → Bool) := [fun _ => false, fun _ => true]
    have sub : top ⊆ constants := by
      intro template ht
      have he : size template = k := of_decide_eq_true (List.mem_filter.mp ht).2
      obtain ⟨c, _, ht⟩ := (signatureClass_size H link template seedAvoid maximal avoidHost).2 he
      have eq : template = fun _ => !c := funext ht
      rw [eq]
      cases c <;> simp [constants]
    exact List.Nodup.length_le_of_subset
      (List.Pairwise.sublist List.filter_sublist distinct) sub
  have hall : List.finRange n ⊆ templates.flatMap (fun t => signatureClass t link) := by
    intro y _
    exact List.mem_flatMap.mpr ⟨fun x => link x y, covers y,
      mem_signatureClass.mpr (fun _ => rfl)⟩
  have hcount := List.Nodup.length_le_of_subset (List.nodup_finRange n) hall
  rw [List.length_finRange, List.length_flatMap] at hcount
  have hsum := sum_atMostTop templates size k (fun template _ =>
    (signatureClass_size H link template seedAvoid maximal avoidHost).1)
  change (templates.map size).sum ≤ (k - 1) * templates.length + top.length at hsum
  change n ≤ (templates.map size).sum at hcount
  omega

end Erdos77.ConsecutiveClasses
