import RobustSignature

/-! Hamming-ball bounds for every inclusion-maximal avoiding seed. -/

namespace Erdos77.MaximalSignature

open Erdos77.ExactSignature
open Erdos77.RobustSignature (distance)

/-- A single outside vertex forces a seed clique matching its link. -/
theorem anchorClique {V : Type} {k : Nat} {G : Coloring V} (template : V → Bool)
    (avoid : ∀ c, ¬ HasClique G c k)
    (insertion : ∃ c, HasClique (insert G template) c k) :
    ∃ c xs, xs.length + 1 = k ∧ Clique G c xs ∧ ∀ x ∈ xs, template x = c := by
  classical
  obtain ⟨c, ys, hys, hy⟩ := insertion
  let xs := ys.filterMap id
  have hm : ∀ x ∈ xs, some x ∈ ys := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_filterMap.mp hx
    exact hz
  have hc : Clique G c xs := by
    constructor
    · apply List.Pairwise.filterMap id _ hy.nodup
      intro a b hn x hx y hy heq
      exact hn (hx.trans (heq ▸ hy).symm)
    · intro x hx y hy' hne
      exact hy.mono _ (hm x hx) _ (hm y hy') (by simpa using hne)
  have len (l : List (Option V)) (hn : l.Nodup) :
      (l.filterMap id).length + (if none ∈ l then 1 else 0) = l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hs := List.nodup_cons.mp hn
      have hi := ih hs.2
      cases x with
      | none =>
        rw [List.filterMap_cons_none (show id (none : Option V) = none from rfl)]
        simp only [List.mem_cons, true_or, if_true, List.length_cons]
        rw [if_neg hs.1, Nat.add_zero] at hi
        rw [hi]
      | some x =>
        rw [List.filterMap_cons_some (show id (some x) = some x from rfl)]
        simp only [List.length_cons, List.mem_cons, reduceCtorEq, false_or]
        omega
  have hl := len ys hy.nodup
  have hnew : none ∈ ys := by
    apply Classical.byContradiction
    intro hn
    exact avoid c ⟨xs, by simpa [xs, hn, hys] using hl, hc⟩
  refine ⟨c, xs, by simpa [xs, hnew, hys] using hl, hc, ?_⟩
  intro x hx
  exact hy.mono (some x) (hm x hx) none hnew (by simp)

private def pull {V W : Type} (G : Coloring V) (f : W → V) : Coloring W :=
  ⟨fun x y => G.edge (f x) (f y), fun x y => G.symm (f x) (f y)⟩

private theorem liftClique {V W : Type} {G : Coloring V} {f : W → V}
    (inj : ∀ {x y}, f x = f y → x = y) {c : Bool} {xs : List W}
    (h : Clique (pull G f) c xs) : Clique G c (xs.map f) := by
  constructor
  · exact List.Pairwise.map f (fun _ _ hne eq => hne (inj eq)) h.nodup
  · intro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact h.mono _ hx' _ hy' (fun eq => hne (congrArg f eq))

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

private def flip {V : Type} (G : Coloring V) : Coloring V :=
  ⟨fun x y => !G.edge x y, fun x y => congrArg Bool.not (G.symm x y)⟩

private theorem unflip {V : Type} {G : Coloring V} {c : Bool} {size : Nat}
    (h : HasClique (flip G) c size) : HasClique G (!c) size := by
  obtain ⟨xs, hl, hc⟩ := h
  refine ⟨xs, hl, hc.nodup, ?_⟩
  intro x hx y hy hne
  simpa [flip] using congrArg Bool.not (hc.mono x hx y hy hne)

/-- A bucket agreeing with a fixed seed clique cannot reach the forcing order. -/
theorem certificateBucket_lt {V W : Type} {G : Coloring V} {H : Coloring W}
    {link : V → W → Bool} {c : Bool} {xs : List V} {rows : List W}
    {a t bound : Nat} (hx : Clique G c xs) (size : xs.length + a = t)
    (nd : rows.Nodup) (same : ∀ x ∈ xs, ∀ y ∈ rows, link x y = c)
    (forcing : Forces (Fin bound) a t)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c t) :
    rows.length < bound := by
  classical
  apply Classical.byContradiction
  intro hn
  have hle : bound ≤ rows.length := by omega
  let f (i : Fin bound) : W := rows[(Fin.castLE hle i).val]
  have inj {i j : Fin bound} (eq : f i = f j) : i = j := by
    apply Fin.ext
    simpa [f, nd.idxOf_getElem] using congrArg (fun v => rows.idxOf v) eq
  let sub := pull H f
  have hAvoid (c : Bool) : ¬ HasClique sub c t := by
    rintro ⟨ys, hl, hy⟩
    have hh := liftClique (G := H) inj hy
    apply avoidHost c
    refine ⟨(ys.map f).map Sum.inr, by simpa, ?_⟩
    exact liftClique (G := join G H link) (f := Sum.inr) Sum.inr.inj hh
  have ha : HasClique sub c a := by
    cases c with
    | true => exact (forcing sub).resolve_right (hAvoid false)
    | false =>
      rcases forcing (flip sub) with h | h
      · exact unflip h
      · exact False.elim (hAvoid true (unflip h))
  obtain ⟨ys, hl, hy⟩ := ha
  apply avoidHost c
  refine ⟨xs.map Sum.inl ++ (ys.map f).map Sum.inr, by simpa [hl] using size,
    glue hx (liftClique (G := H) inj hy) ?_⟩
  intro x hxm y hym
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hym
  exact same x hxm (f i) (List.getElem_mem (Fin.castLE hle i).isLt)

/-- Pascal's recurrence, with the usual zero conventions. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, d + 1 => choose n d + choose n (d + 1)

private def certificates {V : Type} : List V → Nat → List (List V)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, d + 1 => (certificates xs d).map (x :: ·) ++ certificates xs (d + 1)

private theorem certificates_length {V : Type} (xs : List V) (d : Nat) :
    (certificates xs d).length = choose xs.length d := by
  induction xs generalizing d with
  | nil => cases d <;> rfl
  | cons x xs ih => cases d <;> simp [certificates, choose, ih]

private theorem certificate_sublist {V : Type} {xs D : List V} {d : Nat}
    (h : D ∈ certificates xs d) : D.Sublist xs ∧ D.length = d := by
  induction xs generalizing d D with
  | nil => cases d <;> simp_all [certificates]
  | cons x xs ih =>
    cases d with
    | zero => simp_all [certificates]
    | succ d =>
      simp only [certificates, List.mem_append, List.mem_map] at h
      rcases h with ⟨D, hD, rfl⟩ | hD
      · have hd := ih hD
        exact ⟨hd.1.cons_cons x, by simp [hd.2]⟩
      · have hd := ih hD
        exact ⟨hd.1.cons x, hd.2⟩

private theorem cover_certificate {V : Type} (p : V → Bool) (xs : List V) (d : Nat)
    (small : (xs.filter p).length ≤ d) (large : d ≤ xs.length) :
    ∃ D ∈ certificates xs d, ∀ x ∈ xs, p x → x ∈ D := by
  induction xs generalizing d with
  | nil =>
    have h : d = 0 := by simpa using large
    subst d
    exact ⟨[], by simp [certificates], by simp⟩
  | cons x xs ih =>
    cases d with
    | zero =>
      refine ⟨[], by simp [certificates], ?_⟩
      intro y hy hp
      have hm : y ∈ (x :: xs).filter p := List.mem_filter.mpr ⟨hy, hp⟩
      have hh : ((x :: xs).filter p).length = 0 := by omega
      rw [List.length_eq_zero_iff.mp hh] at hm
      exact hm
    | succ d =>
      have hd : d ≤ xs.length := by simpa using large
      cases hp : p x with
      | true =>
        have hs : (xs.filter p).length ≤ d := by simpa [List.filter, hp] using small
        obtain ⟨D, hD, hcov⟩ := ih d hs hd
        refine ⟨x :: D, by simp [certificates, hD], ?_⟩
        intro y hy hy'
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact List.mem_cons_of_mem _ (hcov y hy hy')
      | false =>
        by_cases hf : d + 1 ≤ xs.length
        · have hs : (xs.filter p).length ≤ d + 1 := by simpa [List.filter, hp] using small
          obtain ⟨D, hD, hcov⟩ := ih (d + 1) hs hf
          refine ⟨D, by simp [certificates, hD], ?_⟩
          intro y hy hy'
          rcases List.mem_cons.mp hy with rfl | hy
          · simp_all
          · exact hcov y hy hy'
        · have hs : (xs.filter p).length ≤ d := by
            have := List.length_filter_le p xs
            omega
          obtain ⟨D, hD, hcov⟩ := ih d hs hd
          refine ⟨x :: D, by simp [certificates, hD], ?_⟩
          intro y hy hy'
          rcases List.mem_cons.mp hy with rfl | hy
          · simp
          · exact List.mem_cons_of_mem _ (hcov y hy hy')

private theorem filterParts {V : Type} (rows : List V) (p : V → Bool) :
    (rows.filter p).length + (rows.filter fun y => !p y).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons y ys ih => cases h : p y <;> simp [List.filter, h] <;> omega

private theorem cover_length {V W : Type} (rows : List V) (certs : List W)
    (belongs : W → V → Bool) (cap : Nat)
    (cover : ∀ y ∈ rows, ∃ D ∈ certs, belongs D y)
    (bounded : ∀ D ∈ certs, (rows.filter (belongs D)).length ≤ cap) :
    rows.length ≤ certs.length * cap := by
  induction certs generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons y ys =>
      obtain ⟨D, hD, _⟩ := cover y (by simp)
      simp at hD
  | cons D ds ih =>
    let left := rows.filter (belongs D)
    let rest := rows.filter fun y => !belongs D y
    have parts : left.length + rest.length = rows.length := filterParts rows (belongs D)
    have hl : left.length ≤ cap := bounded D (by simp)
    have hr : rest.length ≤ ds.length * cap := ih rest
      (fun y hy => by
        obtain ⟨hy', hnot⟩ := List.mem_filter.mp hy
        obtain ⟨C, hC, hb⟩ := cover y hy'
        rcases List.mem_cons.mp hC with rfl | hm
        · simp [hb] at hnot
        · exact ⟨C, hm, hb⟩)
      (fun C hC => Nat.le_trans
        ((List.filter_sublist (l := rows)).filter (belongs C)).length_le
        (bounded C (List.mem_cons_of_mem _ hC)))
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Every actual radius-e Hamming ball has at most the indicated product of
the exception-certificate count and the off-diagonal avoiding order.

The maximality hypothesis says that adding any one exterior vertex creates
a monochromatic K_k in the seed with that vertex. -/
theorem maximalBall_le {m n k s e bound : Nat} {G : Coloring (Fin m)}
    (errors : 2 * e ≤ k - 1)
    (seedAvoid : ∀ c, ¬ HasClique G c k)
    (H : Coloring (Fin n)) (template : Fin m → Bool) (link : Fin m → Fin n → Bool)
    (maximal : ∀ y, ∃ c, HasClique (insert G (fun x => link x y)) c k)
    (forcing : Forces (Fin bound) (s + 1 + 2 * e) (k + s))
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + s)) :
    ((List.finRange n).filter fun y => decide (distance template link y ≤ e)).length ≤
      choose (k - 1) (2 * e) * (bound - 1) := by
  classical
  let ball := (List.finRange n).filter fun y => decide (distance template link y ≤ e)
  change ball.length ≤ _
  by_cases empty : ball = []
  · simp [empty]
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨c, xs, hxlen, hx, hxc⟩ :=
    anchorClique (fun x => link x z) seedAvoid (maximal z)
  have hlen : xs.length = k - 1 := by omega
  let certs := certificates xs (2 * e)
  let belongs (D : List (Fin m)) (y : Fin n) : Bool :=
    decide (∀ x ∈ xs, x ∉ D → link x y = link x z)
  have close {y : Fin n} (hy : y ∈ ball) : distance template link y ≤ e :=
    of_decide_eq_true (List.mem_filter.mp hy).2
  have hcover : ∀ y ∈ ball, ∃ D ∈ certs, belongs D y := by
    intro y hy
    let bad (x : Fin m) := !(link x y == link x z)
    let dy := (List.finRange m).filter (fun x => !(link x y == template x))
    let dz := (List.finRange m).filter (fun x => !(link x z == template x))
    have hsub : xs.filter bad ⊆ dy ++ dz := by
      intro x hx'
      have hdiff : link x y ≠ link x z := by
        simpa [bad] using (List.mem_filter.mp hx').2
      apply List.mem_append.mpr
      by_cases h : link x z = template x
      · left
        exact List.mem_filter.mpr ⟨by simp, by simpa [← h] using hdiff⟩
      · right
        exact List.mem_filter.mpr ⟨by simp, by simpa using h⟩
    have hbad := List.Nodup.length_le_of_subset
      (List.Pairwise.sublist List.filter_sublist hx.nodup) hsub
    rw [List.length_append] at hbad
    have hDy : dy.length ≤ e := close hy
    have hDz : dz.length ≤ e := close hz
    obtain ⟨D, hD, hmem⟩ := cover_certificate bad xs (2 * e) (by omega) (by omega)
    refine ⟨D, hD, ?_⟩
    apply decide_eq_true
    intro x hxs hxD
    apply Classical.byContradiction
    intro neq
    exact hxD (hmem x hxs (by simpa [bad] using neq))
  have hbounded : ∀ D ∈ certs, (ball.filter (belongs D)).length ≤ bound - 1 := by
    intro D hD
    have hcert := certificate_sublist hD
    let member (x : Fin m) := decide (x ∈ D)
    let remaining := xs.filter fun x => !member x
    let retained := remaining.take (xs.length - 2 * e)
    have hsub : xs.filter member ⊆ D := by
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    have hdel := List.Nodup.length_le_of_subset
      (List.Pairwise.sublist List.filter_sublist hx.nodup) hsub
    have hparts := filterParts xs member
    have hr : xs.length - 2 * e ≤ remaining.length := by
      change (xs.filter member).length + remaining.length = xs.length at hparts
      omega
    have hret : retained.length = xs.length - 2 * e := by
      simp [retained, Nat.min_eq_left hr]
    have hretSub : retained.Sublist xs :=
      (List.take_sublist _ _).trans List.filter_sublist
    have hretClique : Clique G c retained :=
      ⟨List.Pairwise.sublist hretSub hx.nodup,
        fun x hx' y hy' ne => hx.mono x (hretSub.subset hx') y (hretSub.subset hy') ne⟩
    have hrsize : retained.length + (s + 1 + 2 * e) = k + s := by omega
    have nd : (ball.filter (belongs D)).Nodup :=
      List.Pairwise.sublist (List.filter_sublist.trans List.filter_sublist) (List.nodup_finRange n)
    have hlt := certificateBucket_lt hretClique hrsize nd (link := link) (H := H)
      (fun x hx' y hy' => by
        have hrem := (List.take_sublist _ _).subset hx'
        have hnot : x ∉ D := by simpa [remaining, member] using (List.mem_filter.mp hrem).2
        have hb : ∀ x ∈ xs, x ∉ D → link x y = link x z :=
          of_decide_eq_true (List.mem_filter.mp hy').2
        exact (hb x (hretSub.subset hx') hnot).trans (hxc x (hretSub.subset hx')))
      forcing avoidHost
    omega
  have htotal := cover_length ball certs belongs (bound - 1) hcover hbounded
  simpa [certs, certificates_length, hlen] using htotal

end Erdos77.MaximalSignature
