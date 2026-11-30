import Std

/-!
An exact-template bound for the links to a maximum avoiding seed. The Ramsey
forcing properties appear as hypotheses, so only core Lean is needed.
-/

namespace Erdos77.ExactSignature

/-- A symmetric Boolean edge coloring. Diagonal values are immaterial. -/
structure Coloring (V : Type) where
  edge : V → V → Bool
  symm : ∀ x y, edge x y = edge y x

/-- A monochromatic clique listed without repetitions. -/
structure Clique {V : Type} (G : Coloring V) (c : Bool) (xs : List V) : Prop where
  nodup : xs.Nodup
  mono : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → G.edge x y = c

def HasClique {V : Type} (G : Coloring V) (c : Bool) (size : Nat) : Prop :=
  ∃ xs, xs.length = size ∧ Clique G c xs

def Forces (V : Type) (a b : Nat) : Prop :=
  ∀ G : Coloring V, HasClique G true a ∨ HasClique G false b

private def Coloring.pullback {V W : Type} (G : Coloring V) (f : W → V) : Coloring W :=
  ⟨fun x y => G.edge (f x) (f y), fun x y => G.symm (f x) (f y)⟩

private theorem HasClique.map {V W : Type} {G : Coloring V} {f : W → V}
    (hf : ∀ {x y}, f x = f y → x = y) {c : Bool} {size : Nat}
    (h : HasClique (G.pullback f) c size) : HasClique G c size := by
  obtain ⟨xs, hsize, hc⟩ := h
  refine ⟨xs.map f, by simpa, ?_⟩
  constructor
  · exact List.Pairwise.map f (fun _ _ hne heq => hne (hf heq)) hc.nodup
  · intro x hx y hy hne
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact hc.mono x' hx' y' hy' (fun heq => hne (congrArg f heq))

private theorem Forces.ofEmbedding {V W : Type} {a b : Nat} (h : Forces W a b)
    {f : W → V} (hf : ∀ {x y}, f x = f y → x = y) : Forces V a b := by
  intro G
  exact (h (G.pullback f)).elim (fun hc => .inl (hc.map hf)) (fun hc => .inr (hc.map hf))

private def Coloring.flip {V : Type} (G : Coloring V) : Coloring V :=
  ⟨fun x y => !G.edge x y, fun x y => congrArg Bool.not (G.symm x y)⟩

private theorem unflip {V : Type} {G : Coloring V} {c : Bool} {size : Nat}
    (h : HasClique G.flip c size) : HasClique G (!c) size := by
  obtain ⟨xs, hl, hc⟩ := h
  refine ⟨xs, hl, hc.nodup, ?_⟩
  intro x hx y hy hne
  have hcolor := congrArg Bool.not (hc.mono x hx y hy hne)
  simpa [Coloring.flip] using hcolor

/-- Color a single fresh vertex according to the template. -/
def insert {V : Type} (G : Coloring V) (template : V → Bool) : Coloring (Option V) where
  edge
    | some x, some y => G.edge x y
    | some x, none => template x
    | none, some y => template y
    | none, none => false
  symm x y := by cases x <;> cases y <;> first | rfl | exact G.symm _ _

private theorem length_seed_part {V : Type} [DecidableEq V]
    (xs : List (Option V)) (h : xs.Nodup) :
    (xs.filterMap id).length + (if none ∈ xs then 1 else 0) = xs.length := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    cases x with
    | none =>
      rw [List.filterMap_cons_none (show id (none : Option V) = none from rfl)]
      simp only [List.mem_cons, true_or, if_true, List.length_cons]
      have hh := ih hn.2
      rw [if_neg hn.1, Nat.add_zero] at hh
      rw [hh]
    | some x =>
      rw [List.filterMap_cons_some (show id (some x) = some x from rfl)]
      simp only [List.length_cons, List.mem_cons, reduceCtorEq, false_or]
      have hh := ih hn.2
      omega

/-- Maximality forces a matching seed clique after attaching any exact template. -/
theorem matching_seed {V : Type} {k : Nat} {G : Coloring V}
    (maximal : Forces (Option V) k k) (avoid : ∀ c, ¬ HasClique G c k)
    (template : V → Bool) :
    ∃ c ys, ys.length + 1 = k ∧ Clique G c ys ∧ ∀ y ∈ ys, template y = c := by
  classical
  have h : ∃ c, HasClique (insert G template) c k :=
    (maximal (insert G template)).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  obtain ⟨c, xs, hlength, hc⟩ := h
  let ys := xs.filterMap id
  have hmem : ∀ y ∈ ys, some y ∈ xs := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_filterMap.mp hy
    exact hz
  have hseed : Clique G c ys := by
    constructor
    · apply List.Pairwise.filterMap id _ hc.nodup
      intro a b hne x hx y hy heq
      exact hne (hx.trans (heq ▸ hy).symm)
    · intro x hx y hy hne
      exact hc.mono (some x) (hmem x hx) (some y) (hmem y hy) (by simpa using hne)
  have hlen := length_seed_part xs hc.nodup
  have hnew : none ∈ xs := by
    apply Classical.byContradiction
    intro hn
    exact avoid c ⟨ys, by simpa [ys, hn, hlength] using hlen, hseed⟩
  refine ⟨c, ys, ?_, hseed, ?_⟩
  · simpa [ys, hnew, hlength] using hlen
  · intro y hy
    exact hc.mono (some y) (hmem y hy) none hnew (by simp)

/-- The seed and the selected exterior vertices are disjoint, represented by a sum. -/
def join {V W : Type} (G : Coloring V) (H : Coloring W) (link : V → W → Bool) :
    Coloring (Sum V W) where
  edge
    | .inl x, .inl y => G.edge x y
    | .inr x, .inr y => H.edge x y
    | .inl x, .inr y => link x y
    | .inr y, .inl x => link x y
  symm x y := by cases x <;> cases y <;> first | rfl | exact G.symm _ _ | exact H.symm _ _

private theorem glue {V W : Type} {G : Coloring V} {H : Coloring W}
    {link : V → W → Bool} {c : Bool} {xs : List V} {ys : List W}
    (hx : Clique G c xs) (hy : Clique H c ys)
    (hlink : ∀ x ∈ xs, ∀ y ∈ ys, link x y = c) :
    Clique (join G H link) c (xs.map Sum.inl ++ ys.map Sum.inr) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map Sum.inl (fun _ _ hne heq => hne (Sum.inl.inj heq)) hx.nodup
    · exact List.Pairwise.map Sum.inr (fun _ _ hne heq => hne (Sum.inr.inj heq)) hy.nodup
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      simp
  · intro x hxmem y hymem hne
    rcases List.mem_append.mp hxmem with hxmem | hxmem <;>
      rcases List.mem_append.mp hymem with hymem | hymem <;>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxmem <;>
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hymem
    · exact hx.mono a ha b hb (fun heq => hne (congrArg Sum.inl heq))
    · exact hlink a ha b hb
    · exact hlink b hb a ha
    · exact hy.mono a ha b hb (fun heq => hne (congrArg Sum.inr heq))

/-- For a maximum seed, exterior links exactly matching any fixed template
number fewer than any forcing order for a red K_(s+1) or a blue K_(k+s). -/
theorem exactSignature_lt {V : Type} {k s n bound : Nat} {G : Coloring V}
    (maximal : Forces (Option V) k k) (avoidSeed : ∀ c, ¬ HasClique G c k)
    (forcing : Forces (Fin bound) (s + 1) (k + s))
    (H : Coloring (Fin n)) (template : V → Bool) (link : V → Fin n → Bool)
    (same : ∀ x y, link x y = template x)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + s)) : n < bound := by
  apply Classical.byContradiction
  intro hb
  have hle : bound ≤ n := by omega
  have hf : Forces (Fin n) (s + 1) (k + s) :=
    forcing.ofEmbedding (f := Fin.castLE hle)
      (fun heq => Fin.ext (congrArg (fun i : Fin n => i.val) heq))
  have houtside : ∀ c, ¬ HasClique H c (k + s) := by
    intro c hc
    exact avoidHost c (hc.map (G := join G H link) (f := Sum.inr) Sum.inr.inj)
  obtain ⟨c, xs, hxsize, hx, htemplate⟩ := matching_seed maximal avoidSeed template
  have hsmall : HasClique H c (s + 1) := by
    cases c with
    | true => exact (hf H).resolve_right (houtside false)
    | false =>
      rcases hf H.flip with h | h
      · exact unflip h
      · exact False.elim (houtside true (unflip h))
  obtain ⟨ys, hysize, hy⟩ := hsmall
  apply avoidHost c
  refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, glue hx hy ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro x hx y _
    exact (same x y).trans (htemplate x hx)

/-- The universal exact-signature bound with the seed's cardinality explicit. -/
theorem exactSignatureFin_lt {m k s n bound : Nat} {G : Coloring (Fin m)}
    (maximal : Forces (Fin (m + 1)) k k) (avoidSeed : ∀ c, ¬ HasClique G c k)
    (forcing : Forces (Fin bound) (s + 1) (k + s))
    (H : Coloring (Fin n)) (template : Fin m → Bool) (link : Fin m → Fin n → Bool)
    (same : ∀ x y, link x y = template x)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c (k + s)) : n < bound := by
  have hoption : Forces (Option (Fin m)) k k := by
    apply maximal.ofEmbedding (f := Fin.lastCases none some)
    intro x y heq
    induction x using Fin.lastCases <;> induction y using Fin.lastCases <;> simp_all
  exact exactSignature_lt hoption avoidSeed forcing H template link same avoidHost

/-- The upper bound for a specified template, with a matched seed clique of each color. -/
theorem templateSignature_lt {V : Type} {t n a b bound : Nat} {G : Coloring V}
    (H : Coloring (Fin n)) (template : V → Bool) (link : V → Fin n → Bool)
    (same : ∀ x y, link x y = template x)
    {reds blues : List V}
    (red : Clique G true reds) (blue : Clique G false blues)
    (redSame : ∀ x ∈ reds, template x = true)
    (blueSame : ∀ x ∈ blues, template x = false)
    (redSize : reds.length + a = t) (blueSize : blues.length + b = t)
    (forcing : Forces (Fin bound) a b)
    (avoidHost : ∀ c, ¬ HasClique (join G H link) c t) : n < bound := by
  apply Classical.byContradiction
  intro hb
  have hle : bound ≤ n := by omega
  have hf : Forces (Fin n) a b :=
    forcing.ofEmbedding (f := Fin.castLE hle)
      (fun heq => Fin.ext (congrArg (fun i : Fin n => i.val) heq))
  have reject {c : Bool} {xs : List V} {size : Nat} (hx : Clique G c xs)
      (hTemplate : ∀ x ∈ xs, template x = c) (hSize : xs.length + size = t)
      (hy : HasClique H c size) : False := by
    obtain ⟨ys, hyl, hyc⟩ := hy
    apply avoidHost c
    refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, glue hx hyc ?_⟩
    · simpa [hyl] using hSize
    · intro x hx y _
      exact (same x y).trans (hTemplate x hx)
  exact (hf H).elim (reject red redSame redSize) (reject blue blueSame blueSize)

end Erdos77.ExactSignature
