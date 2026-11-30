import ExactSignature

/-! Safe twin attachment in a two-color Ramsey avoiding graph. -/

namespace Erdos77.TwinGrowth

open Erdos77.ExactSignature

/-- For a marked root, at least s other marked vertices would give at least s+1
marked vertices in the clique list. -/
def Safe {V : Type} (G : Coloring V) (marked : V → Bool) (h s : Nat)
    (v : V) (c : Bool) : Prop :=
  ∀ xs, Clique G c xs → xs.length = h → v ∈ xs → (xs.filter marked).length < s + 1

/-- The base vertex always exists; a twin exists precisely for an assigned color. -/
def Vertex {V : Type} (twin : V → Option Bool) :=
  {p : V × Bool // p.2 = false ∨ ∃ c, twin p.1 = some c}

private def root {V : Type} {twin : V → Option Bool} (v : Vertex twin) : V :=
  v.val.1

private def tag {V : Type} {twin : V → Option Bool} (v : Vertex twin) : Bool :=
  v.val.2

/-- Edges across distinct roots copy the old coloring. The within-root edge has
the assigned twin color. -/
def twinGraph {V : Type} [DecidableEq V] (G : Coloring V) (twin : V → Option Bool) :
    Coloring (Vertex twin) where
  edge x y := if root x = root y then (twin (root x)).getD false else G.edge (root x) (root y)
  symm x y := by
    by_cases h : root x = root y
    · simp [h]
    · simp [h, Ne.symm h, G.symm (root x) (root y)]

private def pick {V : Type} {twin : V → Option Bool} (b : Bool) (v : Vertex twin) :
    Option V := if tag v = b then some (root v) else none

private theorem pick_eq {V : Type} {twin : V → Option Bool}
    {b : Bool} {v : Vertex twin} {r : V} (h : pick b v = some r) :
    tag v = b ∧ root v = r := by
  by_cases hb : tag v = b <;> simp_all [pick]

private theorem pick_nodup {V : Type} {twin : V → Option Bool}
    {ys : List (Vertex twin)} (h : ys.Nodup) (b : Bool) : (ys.filterMap (pick b)).Nodup := by
  apply List.Pairwise.filterMap (pick b) _ h
  intro u v ne a ha a' ha' eq
  obtain ⟨hut, hur⟩ := pick_eq ha
  obtain ⟨hvt, hvr⟩ := pick_eq ha'
  apply ne
  exact Subtype.ext (Prod.ext (hur.trans (eq.trans hvr.symm)) (hut.trans hvt.symm))

private theorem pick_lengths {V : Type} {twin : V → Option Bool}
    (ys : List (Vertex twin)) :
    (ys.filterMap (pick false)).length + (ys.filterMap (pick true)).length = ys.length := by
  induction ys with
  | nil => rfl
  | cons v vs ih =>
    cases ht : tag v <;> simp [pick, ht] <;> omega

private theorem filter_parts {V : Type} (xs : List V) (p : V → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega

/-- A nodup sublist of a clique's vertices can be extended inside that clique.
The supplied marked sublist remains marked in the resulting clique. -/
private theorem fill_clique {V : Type} [DecidableEq V] {G : Coloring V} {c : Bool}
    {xs ws : List V} {h : Nat} (hx : Clique G c xs) (hw : ws.Nodup) (sub : ws ⊆ xs)
    (small : ws.length ≤ h) (large : h ≤ xs.length) (marked : V → Bool)
    (allMarked : ∀ v ∈ ws, marked v = true) :
    ∃ zs, Clique G c zs ∧ zs.length = h ∧ ws ⊆ zs ∧
      ws.length ≤ (zs.filter marked).length := by
  let p := fun x => ws.contains x
  let rest := xs.filter fun x => !p x
  let fill := rest.take (h - ws.length)
  have gone : (xs.filter p).length ≤ ws.length := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.sublist List.filter_sublist hx.nodup)
    intro x hm
    simpa [p] using (List.mem_filter.mp hm).2
  have parts := filter_parts xs p
  change (xs.filter p).length + rest.length = xs.length at parts
  have left : h - ws.length ≤ rest.length := by omega
  have hf : fill.length = h - ws.length := by simp [fill, Nat.min_eq_left left]
  have hsub : fill ⊆ xs := ((List.take_sublist _ _).trans List.filter_sublist).subset
  have hnot : ∀ v ∈ fill, v ∉ ws := by
    intro v hv
    simpa [rest, p] using (List.mem_filter.mp ((List.take_sublist _ _).subset hv)).2
  refine ⟨ws ++ fill, ?_, by simp [hf, Nat.add_sub_of_le small], ?_, ?_⟩
  · constructor
    · apply List.nodup_append.mpr
      refine ⟨hw, List.Pairwise.sublist ((List.take_sublist _ _).trans List.filter_sublist)
        hx.nodup, ?_⟩
      intro a ha b hb eq
      exact hnot b hb (eq ▸ ha)
    · intro x hxm y hym ne
      have incl : ws ++ fill ⊆ xs := fun _ hm =>
        (List.mem_append.mp hm).elim (fun h => sub h) (fun h => hsub h)
      exact hx.mono x (incl hxm) y (incl hym) ne
  · exact fun _ hv => List.mem_append_left _ hv
  · apply List.Nodup.length_le_of_subset hw
    intro v hv
    exact List.mem_filter.mpr ⟨List.mem_append_left _ hv, allMarked v hv⟩

/-- Safe twins preserve avoidance at t=k+s when t is at most 2k−2.
The assignment may select all safe marked roots or any subset of them. -/
theorem safeTwin_avoids {V : Type} [DecidableEq V] {G : Coloring V} {k s : Nat}
    (_range : k + s ≤ 2 * k - 2) (avoid : ∀ c, ¬ HasClique G c k)
    (marked : V → Bool) (twin : V → Option Bool)
    (valid : ∀ v c, twin v = some c →
      marked v = true ∧ Safe G marked ((k + s + 1) / 2) s v c) :
    ∀ c, ¬ HasClique (twinGraph G twin) c (k + s) := by
  intro c hc
  obtain ⟨ys, hlen, hy⟩ := hc
  let bases := ys.filterMap (pick false)
  let twins := ys.filterMap (pick true)
  let roots := bases ++ twins.filter (fun v => !bases.contains v)
  let doubles := twins.filter (fun v => bases.contains v)
  have hb : bases.Nodup := pick_nodup hy.nodup false
  have ht : twins.Nodup := pick_nodup hy.nodup true
  have hd : doubles.Nodup := List.Pairwise.sublist List.filter_sublist ht
  have hrootNodup : roots.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hb, List.Pairwise.sublist List.filter_sublist ht, ?_⟩
    intro a ha b hb' eq
    have hn : b ∉ bases := by simpa using (List.mem_filter.mp hb').2
    exact hn (eq ▸ ha)
  have repr (b : Bool) {r : V} (hr : r ∈ ys.filterMap (pick b)) :
      ∃ v ∈ ys, tag v = b ∧ root v = r := by
    obtain ⟨v, hv, hp⟩ := List.mem_filterMap.mp hr
    exact ⟨v, hv, pick_eq hp⟩
  have rootsRepr {r : V} (hr : r ∈ roots) : ∃ v ∈ ys, root v = r := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, hv, _, he⟩ := repr false hr
      exact ⟨v, hv, he⟩
    · obtain ⟨v, hv, _, he⟩ := repr true (List.mem_filter.mp hr).1
      exact ⟨v, hv, he⟩
  have hr : Clique G c roots := by
    refine ⟨hrootNodup, ?_⟩
    intro x hxm y hym ne
    obtain ⟨u, hu, hxu⟩ := rootsRepr hxm
    obtain ⟨v, hv, hyv⟩ := rootsRepr hym
    have hn : root u ≠ root v := by simpa [hxu, hyv] using ne
    have hn' : u ≠ v := fun eq => hn (congrArg root eq)
    simpa [twinGraph, hn, hxu, hyv, ne] using hy.mono u hu v hv hn'
  have qsmall : roots.length < k := by
    apply Classical.byContradiction
    intro hn
    have hsub := List.take_sublist k roots
    exact avoid c ⟨roots.take k, by simp [Nat.min_eq_left (show k ≤ roots.length by omega)],
      List.Pairwise.sublist hsub hr.nodup,
      fun x hx y hy ne => hr.mono x (hsub.subset hx) y (hsub.subset hy) ne⟩
  have count : roots.length + doubles.length = k + s := by
    have pp := filter_parts twins (fun v => bases.contains v)
    have tot := pick_lengths ys
    change bases.length + twins.length = ys.length at tot
    simp only [roots, List.length_append] at *
    change doubles.length + (twins.filter fun v => !bases.contains v).length =
      twins.length at pp
    omega
  have doubleBase : doubles ⊆ bases := by
    intro v hv
    simpa using (List.mem_filter.mp hv).2
  have doubleRoot : doubles ⊆ roots := fun _ hv => List.mem_append_left _ (doubleBase hv)
  have leRoot := List.Nodup.length_le_of_subset hd doubleRoot
  have enough : s + 1 ≤ doubles.length := by omega
  have hq : (k + s + 1) / 2 ≤ roots.length := by omega
  have hs : s + 1 ≤ (k + s + 1) / 2 := by omega
  have doubleColor {v : V} (hv : v ∈ doubles) : twin v = some c := by
    obtain ⟨u, hu, hut, hur⟩ := repr false (doubleBase hv)
    obtain ⟨w, hw, hwt, hwr⟩ := repr true (List.mem_filter.mp hv).1
    have hne : u ≠ w := by
      intro eq
      have ht := congrArg tag eq
      simp [hut, hwt] at ht
    have sameRoot : root u = root w := hur.trans hwr.symm
    obtain ⟨d, hd⟩ : ∃ d, twin (root w) = some d := by
      rcases w.property with h | h
      · change tag w = false at h
        simp [hwt] at h
      · exact h
    rw [hwr] at hd
    have edgeColor := hy.mono u hu w hw hne
    have eq : d = c := by simpa [twinGraph, sameRoot, hur, hwr, hd] using edgeColor
    exact eq ▸ hd
  let ws := doubles.take (s + 1)
  have wsLen : ws.length = s + 1 := by simp [ws, Nat.min_eq_left enough]
  have wsSub : ws.Sublist doubles := List.take_sublist _ _
  obtain ⟨zs, hz, hzlen, wz, hzmarked⟩ :=
    fill_clique hr (List.Pairwise.sublist wsSub hd)
      (fun _ hv => doubleRoot (wsSub.subset hv)) (by omega : ws.length ≤ (k + s + 1) / 2)
      hq marked (fun _ hv => (valid _ c (doubleColor (wsSub.subset hv))).1)
  have nonempty : ws ≠ [] := by
    intro he
    simp [he] at wsLen
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  have bad := (valid _ c (doubleColor (wsSub.subset hv))).2 zs hz hzlen (wz hv)
  omega

/-- Choose a safe color at every marked vertex where one exists. -/
noncomputable def chooseTwin {V : Type} (G : Coloring V) (marked : V → Bool)
    (h s : Nat) (v : V) : Option Bool := by
  classical
  exact if marked v then
    if Safe G marked h s v true then some true
    else if Safe G marked h s v false then some false else none
  else none

theorem chooseTwin_valid {V : Type} (G : Coloring V) (marked : V → Bool)
    (h s : Nat) (v : V) (c : Bool) (hc : chooseTwin G marked h s v = some c) :
    marked v = true ∧ Safe G marked h s v c := by
  unfold chooseTwin at hc
  split at hc
  · rename_i hm
    split at hc
    · rename_i hs
      simp only [Option.some.injEq] at hc
      exact ⟨hm, hc ▸ hs⟩
    · split at hc
      · rename_i hs
        simp only [Option.some.injEq] at hc
        exact ⟨hm, hc ▸ hs⟩
      · cases hc
  · cases hc

theorem isSome_chooseTwin_iff {V : Type} (G : Coloring V) (marked : V → Bool)
    (h s : Nat) (v : V) :
    (chooseTwin G marked h s v).isSome = true ↔
      marked v = true ∧ (Safe G marked h s v true ∨ Safe G marked h s v false) := by
  unfold chooseTwin
  split <;> rename_i hm
  · split <;> rename_i hr
    · simp [hm, hr]
    · split <;> rename_i hb <;> simp [hm, hr, hb]
  · simp [hm]

/-- Attach twins at all marked vertices with a safe color and keep avoidance. -/
theorem allSafeTwins_avoid {V : Type} [DecidableEq V] {G : Coloring V} {k s : Nat}
    (bounds : k + s ≤ 2 * k - 2) (avoid : ∀ c, ¬ HasClique G c k) (marked : V → Bool) :
    ∀ c, ¬ HasClique (twinGraph G (chooseTwin G marked ((k + s + 1) / 2) s))
      c (k + s) :=
  safeTwin_avoids bounds avoid marked _ (chooseTwin_valid G marked _ _)

private def baseVertex {V : Type} (twin : V → Option Bool) (v : V) : Vertex twin :=
  ⟨(v, false), Or.inl rfl⟩

private def extraVertex {V : Type} (twin : V → Option Bool) (v : V) :
    Option (Vertex twin) :=
  match h : twin v with
  | none => none
  | some c => some ⟨(v, true), Or.inr ⟨c, h⟩⟩

private theorem extraVertex_spec {V : Type} {twin : V → Option Bool}
    {v : V} {x : Vertex twin} (h : extraVertex twin v = some x) :
    root x = v ∧ tag x = true := by
  unfold extraVertex at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

/-- Enumerate the base vertices and the selected twins. -/
def vertices {n : Nat} (twin : Fin n → Option Bool) : List (Vertex twin) :=
  (List.finRange n).map (baseVertex twin) ++ (List.finRange n).filterMap (extraVertex twin)

theorem vertices_length {n : Nat} (twin : Fin n → Option Bool) :
    (vertices twin).length = n + ((List.finRange n).filter fun v => (twin v).isSome).length := by
  have extra (v : Fin n) : (extraVertex twin v).isSome = (twin v).isSome := by
    unfold extraVertex
    split <;> simp_all <;> rfl
  simp [vertices, List.length_filterMap_eq_countP, List.countP_eq_length_filter, extra]

theorem vertices_nodup {n : Nat} (twin : Fin n → Option Bool) : (vertices twin).Nodup := by
  unfold vertices
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map _ (fun x y ne eq =>
    ne (congrArg root eq)) (List.nodup_finRange n), ?_, ?_⟩
  · apply List.Pairwise.filterMap (extraVertex twin) _ (List.nodup_finRange n)
    intro x y ne u hu v hv eq
    exact ne ((extraVertex_spec hu).1.symm.trans (eq ▸ (extraVertex_spec hv).1))
  · intro x hx y hy eq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, _, hw⟩ := List.mem_filterMap.mp hy
    have h := (extraVertex_spec hw).2
    rw [← eq] at h
    cases h

theorem mem_vertices {n : Nat} (twin : Fin n → Option Bool) (x : Vertex twin) :
    x ∈ vertices twin := by
  obtain ⟨⟨v,b⟩, h⟩ := x
  cases b with
  | false =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, by simp, rfl⟩)
  | true =>
    have ht : ∃ c, twin v = some c := h.resolve_left (by simp)
    obtain ⟨c, hc⟩ := ht
    apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨v, by simp, ?_⟩
    unfold extraVertex
    split <;> simp_all

end Erdos77.TwinGrowth
