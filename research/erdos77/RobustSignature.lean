import ExactSignature

/-!
A finite Hamming-ball bound for signatures on a near-maximum Ramsey seed.

In `robustBall_lt`, take `m = R(k,k) - 1 - q`, `w = R(u+1,u+1) - 1`,
and `bound = R(s+u,k+s)`. The hypotheses give the corresponding forcing
orders and actual avoiding colorings. Every seed–exterior edge is present
in `join G H link`. The Hamming-ball count filters the individual exterior
indices and therefore counts vertices even when their signatures coincide.

The sole import provides the symmetric Boolean coloring, clique, forcing,
and join definitions. It in turn imports only `Std`.
-/

namespace Erdos77.RobustSignature

open Erdos77.ExactSignature

private def pull {V W : Type} (G : Coloring V) (f : W → V) : Coloring W :=
  ⟨fun x y => G.edge (f x) (f y), fun x y => G.symm (f x) (f y)⟩

private theorem mapClique {V W : Type} {G : Coloring V} {f : W → V}
    (inj : ∀ {x y}, f x = f y → x = y) {c : Bool} {xs : List W}
    (h : Clique (pull G f) c xs) : Clique G c (xs.map f) := by
  constructor
  · exact List.Pairwise.map f (fun _ _ hne eq => hne (inj eq)) h.nodup
  · intro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact h.mono _ hx' _ hy' (fun eq => hne (congrArg f eq))

private theorem transportForces {V W : Type} {a b : Nat} (h : Forces W a b)
    {f : W → V} (inj : ∀ {x y}, f x = f y → x = y) : Forces V a b := by
  intro G
  have lift {c : Bool} {size : Nat} (hc : HasClique (pull G f) c size) :
      HasClique G c size := by
    obtain ⟨xs, hl, hc⟩ := hc
    exact ⟨xs.map f, by simpa, mapClique inj hc⟩
  exact (h (pull G f)).elim (fun hc => .inl (lift hc)) (fun hc => .inr (lift hc))

private def reverseColors {V : Type} (G : Coloring V) : Coloring V :=
  ⟨fun x y => !G.edge x y, fun x y => congrArg Bool.not (G.symm x y)⟩

private theorem reverseClique {V : Type} {G : Coloring V} {c : Bool} {a : Nat}
    (h : HasClique (reverseColors G) c a) : HasClique G (!c) a := by
  obtain ⟨xs, heq, hc⟩ := h
  refine ⟨xs, heq, hc.nodup, ?_⟩
  intro x hx y hy hne
  simpa [reverseColors] using congrArg Bool.not (hc.mono x hx y hy hne)

private theorem takeClique {V : Type} {G : Coloring V} {c : Bool} {xs : List V}
    (hc : Clique G c xs) (j : Nat) : Clique G c (xs.take j) := by
  have sub := List.take_sublist j xs
  exact ⟨List.Pairwise.sublist sub hc.nodup,
    fun x hx y hy hne => hc.mono x (sub.subset hx) y (sub.subset hy) hne⟩

private theorem joinClique {V W : Type} {G : Coloring V} {H : Coloring W}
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

/-- The Hamming distance from the exterior vertex's signature to the template. -/
def distance {m n : Nat} (template : Fin m → Bool) (link : Fin m → Fin n → Bool)
    (y : Fin n) : Nat :=
  ((List.finRange m).filter fun x => !(link x y == template x)).length

private theorem filterLengths {V : Type} (xs : List V) (p : V → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega

private theorem deleteErrors {m n e : Nat} {t : Fin m → Bool} {link : Fin m → Fin n → Bool}
    (near : ∀ y, distance t link y ≤ e) (ys : List (Fin n)) :
    ∃ kept : List (Fin m), kept.Sublist (List.finRange m) ∧
      m ≤ kept.length + ys.length * e ∧
      ∀ x ∈ kept, ∀ y ∈ ys, link x y = t x := by
  induction ys with
  | nil => exact ⟨List.finRange m, .refl _, by simp, by simp⟩
  | cons y ys ih =>
    obtain ⟨kept, hsub, hlen, hok⟩ := ih
    let p := fun x => link x y == t x
    have hbad : (kept.filter fun x => !p x).length ≤ e :=
      Nat.le_trans (hsub.filter (fun x => !p x)).length_le (near y)
    have parts := filterLengths kept p
    refine ⟨kept.filter p, List.filter_sublist.trans hsub, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro x hx z hz
      obtain ⟨hx', hp⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp hz with rfl | hz
      · exact eq_of_beq hp
      · exact hok _ hx' _ hz

private theorem sumLength {V W : Type} (xs : List (Sum V W)) :
    (xs.filterMap Sum.getLeft?).length + (xs.filterMap Sum.getRight?).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons, Sum.getLeft?, Sum.getRight?] <;> omega

private theorem leftMem {V W : Type} {xs : List (Sum V W)} {x : V} :
    x ∈ xs.filterMap Sum.getLeft? → Sum.inl x ∈ xs := by
  intro h
  obtain ⟨z, hz, heq⟩ := List.mem_filterMap.mp h
  cases z <;> simp [Sum.getLeft?] at heq
  subst_vars
  assumption

private theorem rightMem {V W : Type} {xs : List (Sum V W)} {y : W} :
    y ∈ xs.filterMap Sum.getRight? → Sum.inr y ∈ xs := by
  intro h
  obtain ⟨z, hz, heq⟩ := List.mem_filterMap.mp h
  cases z <;> simp [Sum.getRight?] at heq
  subst_vars
  assumption

private theorem splitClique {V W : Type} {G : Coloring V} {H : Coloring W}
    {l : V → W → Bool} {c : Bool} {xs : List (Sum V W)} (hc : Clique (join G H l) c xs) :
    Clique G c (xs.filterMap Sum.getLeft?) ∧ Clique H c (xs.filterMap Sum.getRight?) := by
  constructor
  · constructor
    · apply List.Pairwise.filterMap Sum.getLeft? _ hc.nodup
      intro a b h x hx y hy eq
      cases a <;> cases b <;> simp_all [Sum.getLeft?]
    · exact fun x hx y hy ne => hc.mono _ (leftMem hx) _ (leftMem hy)
        (fun eq => ne (Sum.inl.inj eq))
  · constructor
    · apply List.Pairwise.filterMap Sum.getRight? _ hc.nodup
      intro a b h x hx y hy eq
      cases a <;> cases b <;> simp_all [Sum.getRight?]
    · exact fun x hx y hy ne => hc.mono _ (rightMem hx) _ (rightMem hy)
        (fun eq => ne (Sum.inr.inj eq))

private def sumIndex {a b : Nat} : Fin (a+b) → Sum (Fin a) (Fin b) :=
  Fin.addCases Sum.inl Sum.inr

private theorem sumIndexInj {a b : Nat} {x y : Fin (a+b)} :
    sumIndex x = sumIndex y → x = y := by
  induction x using Fin.addCases <;> induction y using Fin.addCases <;> simp [sumIndex] <;> exact fun h => congrArg _ h

/-- Adding an avoiding witness for u+1 to the retained coordinates forces a
template-matching seed clique. The retained set is explicitly enumerated. -/
theorem matching_after_deletion {m q w k u : Nat} {G : Coloring (Fin m)}
    (seedForces : Forces (Fin (m+q+1)) k k) (seedAvoid : ∀ c, ¬ HasClique G c k)
    (fresh : Coloring (Fin w)) (freshAvoid : ∀ c, ¬ HasClique fresh c (u+1))
    (t : Fin m → Bool) (kept : List (Fin m)) (distinct : kept.Nodup)
    (enough : m+q+1 ≤ kept.length + w) :
    ∃ c xs, xs.length = k-u ∧ Clique G c xs ∧ ∀ x ∈ xs, x ∈ kept ∧ t x = c := by
  let index : Fin kept.length → Fin m := fun i => kept[i.val]
  have indexInj {i j} (h : index i = index j) : i = j := by
    apply Fin.ext
    simpa [index, distinct.idxOf_getElem] using congrArg (fun v => kept.idxOf v) h
  let chart : Fin (m+q+1) → Sum (Fin kept.length) (Fin w) :=
    fun i => sumIndex (Fin.castLE enough i)
  have hf : Forces (Sum (Fin kept.length) (Fin w)) k k :=
    transportForces seedForces (f := chart) (fun h =>
      Fin.ext (congrArg (fun i : Fin (kept.length+w) => i.val) (sumIndexInj h)))
  let old := pull G index
  let l := fun (x : Fin kept.length) (_ : Fin w) => t (index x)
  let combined := join old fresh l
  obtain ⟨c, xs, hl, hc⟩ : ∃ c, HasClique combined c k :=
    (hf combined).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  let left := xs.filterMap Sum.getLeft?
  let right := xs.filterMap Sum.getRight?
  have hs : left.length + right.length = k := (sumLength xs).trans hl
  obtain ⟨hL, hR⟩ := splitClique (G := old) (H := fresh) (l := l) hc
  have small : right.length ≤ u := by
    apply Classical.byContradiction
    intro hn
    exact freshAvoid c ⟨right.take (u+1), by simp [Nat.min_eq_left (show u+1 ≤ right.length by omega)],
      takeClique hR _⟩
  have nonempty : right ≠ [] := by
    intro he
    have he' : right.length = 0 := by rw [he]; rfl
    exact seedAvoid c ⟨left.map index, by simp [show left.length = k by omega],
      mapClique indexInj hL⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  let chosen := left.take (k-u)
  refine ⟨c, chosen.map index, ?_, mapClique indexInj (takeClique hL _), ?_⟩
  · simp [chosen, Nat.min_eq_left (show k-u ≤ left.length by omega)]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have hz' : z ∈ left := (List.take_sublist _ _).subset hz
    exact ⟨List.getElem_mem z.isLt, hc.mono (Sum.inl z) (leftMem hz') (Sum.inr v) (rightMem hv) (by simp)⟩

/-- If all n exterior vertices are within radius e, their order is below the
off-diagonal forcing order. The seed has m vertices and deficit q, and the
fresh avoidance witness has w vertices. -/
theorem robustSignature_lt {m n q w k s u e bound : Nat} {G : Coloring (Fin m)}
    (hu : u ≤ k) (slack : q + (2 * (s+u)) * e < w)
    (seedForces : Forces (Fin (m+q+1)) k k) (seedAvoid : ∀ c, ¬ HasClique G c k)
    (fresh : Coloring (Fin w)) (freshAvoid : ∀ c, ¬ HasClique fresh c (u+1))
    (forcing : Forces (Fin bound) (s+u) (k+s))
    (H : Coloring (Fin n)) (t : Fin m → Bool) (link : Fin m → Fin n → Bool)
    (near : ∀ y, distance t link y ≤ e)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k+s)) : n < bound := by
  apply Classical.byContradiction
  intro hn
  have hle : bound ≤ n := by omega
  have hf : Forces (Fin n) (s+u) (k+s) :=
    transportForces forcing (f := Fin.castLE hle)
      (fun eq => Fin.ext (congrArg (fun i : Fin n => i.val) eq))
  have exteriorAvoid (c : Bool) : ¬ HasClique H c (k+s) := by
    rintro ⟨xs, hl, hc⟩
    apply avoidHost c
    exact ⟨xs.map Sum.inr, by simpa,
      mapClique (G := join G H link) (f := Sum.inr) Sum.inr.inj hc⟩
  have red := (hf H).resolve_right (exteriorAvoid false)
  have blue : HasClique H false (s+u) := by
    rcases hf (reverseColors H) with hb | hr
    · exact reverseClique hb
    · exact False.elim (exteriorAvoid true (reverseClique hr))
  obtain ⟨rs, hrs, red⟩ := red
  obtain ⟨bs, hbs, blue⟩ := blue
  obtain ⟨kept, sub, hlen, agree⟩ := deleteErrors near (rs++bs)
  have hsum : (rs++bs).length = 2*(s+u) := by simp [hrs, hbs, Nat.two_mul]
  rw [hsum] at hlen
  obtain ⟨c, xs, hxs, mono, matched⟩ :=
    matching_after_deletion seedForces seedAvoid fresh freshAvoid t kept
      (List.Pairwise.sublist sub (List.nodup_finRange m)) (by omega)
  have finish (ys : List (Fin n)) (hys : ys.length = s+u)
      (hc : Clique H c ys) (incl : ∀ y ∈ ys, y ∈ rs++bs) : False := by
    apply avoidHost c
    refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, joinClique mono hc ?_⟩
    · simp only [List.length_append, List.length_map, hxs, hys]
      omega
    · intro x hx y hy
      exact (agree x (matched x hx).1 y (incl y hy)).trans (matched x hx).2
  cases c with
  | false => exact finish bs hbs blue (fun _ h => List.mem_append_right _ h)
  | true => exact finish rs hrs red (fun _ h => List.mem_append_left _ h)

/-- The number of exterior vertices in the actual Hamming ball about an arbitrary
template is strictly less than the forcing order. Exterior vertices may have
identical signatures. -/
theorem robustBall_lt {m n q w k s u e bound : Nat} {G : Coloring (Fin m)}
    (hu : u ≤ k) (slack : q + (2*(s+u))*e < w)
    (seedForces : Forces (Fin (m+q+1)) k k) (seedAvoid : ∀ c, ¬ HasClique G c k)
    (fresh : Coloring (Fin w)) (freshAvoid : ∀ c, ¬ HasClique fresh c (u+1))
    (forcing : Forces (Fin bound) (s+u) (k+s))
    (H : Coloring (Fin n)) (t : Fin m → Bool) (link : Fin m → Fin n → Bool)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k+s)) :
    ((List.finRange n).filter fun y => decide (distance t link y ≤ e)).length < bound := by
  let ball := (List.finRange n).filter fun y => decide (distance t link y ≤ e)
  let f : Fin ball.length → Fin n := fun i => ball[i.val]
  have nd : ball.Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_finRange n)
  have hf {i j} (eq : f i = f j) : i = j := by
    apply Fin.ext
    simpa [f, nd.idxOf_getElem] using congrArg (fun v => ball.idxOf v) eq
  let subLink := fun x y => link x (f y)
  apply robustSignature_lt hu slack seedForces seedAvoid fresh freshAvoid forcing (pull H f) t subLink
  · intro y
    have hm : f y ∈ ball := List.getElem_mem y.isLt
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro c
    rintro ⟨xs, hl, hc⟩
    let embed := Sum.map (id : Fin m → Fin m) f
    have inj {x y} (eq : embed x = embed y) : x = y := by
      cases x <;> cases y <;> simp [embed] at eq ⊢
      · exact eq
      · exact hf eq
    have hc' : Clique (pull (join G H link) embed) c xs := by
      refine ⟨hc.nodup, ?_⟩
      intro x hx y hy ne
      have h := hc.mono x hx y hy ne
      cases x <;> cases y <;> exact h
    exact avoidHost c ⟨xs.map embed, by simpa, mapClique inj hc'⟩

end Erdos77.RobustSignature
