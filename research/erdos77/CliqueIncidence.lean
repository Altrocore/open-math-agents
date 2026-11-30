import ExactSignature

/-! A finite double count for a family of monochromatic cliques. -/

namespace Erdos77.CliqueIncidence

open Erdos77.ExactSignature

private def hits {V : Type} (xs : List V) (p : V → Bool) : Nat :=
  (xs.filter p).length

/-- Count incidences either by rows or by columns. Repeated rows are allowed. -/
theorem transpose_count {R V : Type} (rows : List R) (vertices : List V)
    (inc : R → V → Bool) :
    (rows.map (fun r => (vertices.filter (inc r)).length)).sum =
      (vertices.map (fun v => (rows.filter (fun r => inc r v)).length)).sum := by
  change (rows.map (fun r => hits vertices (inc r))).sum =
    (vertices.map (fun v => hits rows (fun r => inc r v))).sum
  have addRow (r : R) (rs : List R) (vs : List V) :
      (vs.map (fun v => hits (r :: rs) (fun q => inc q v))).sum =
        hits vs (inc r) + (vs.map (fun v => hits rs (fun q => inc q v))).sum := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      cases hb : inc r v <;>
        simp [hits, List.filter, hb] at ih ⊢ <;> omega
  induction rows with
  | nil =>
    simp only [List.map_nil, List.sum_nil, hits, List.filter_nil, List.length_nil]
    induction vertices with
    | nil => rfl
    | cons v vs ih => simpa using ih
  | cons r rs ih =>
    rw [addRow]
    simpa using congrArg (fun z => hits vertices (inc r) + z) ih

private theorem mapSum_le {V : Type} (xs : List V) (f g : V → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem mapSum_const {V : Type} (xs : List V) (d : Nat) :
    (xs.map (fun _ => d)).sum = xs.length * d := by
  induction xs <;> simp_all [Nat.succ_mul, Nat.add_comm]

/-- If every row meets at least s of the listed vertices and each vertex lies
in at most delta rows, then the number of incidences bounds the row count. -/
theorem atLeast_mul_le_atMost {R V : Type} (rows : List R) (outside : List V)
    (inc : R → V → Bool) (s delta : Nat)
    (rowLower : ∀ r ∈ rows, s ≤ (outside.filter (inc r)).length)
    (colUpper : ∀ v ∈ outside, (rows.filter (fun r => inc r v)).length ≤ delta) :
    rows.length * s ≤ outside.length * delta := by
  calc
    rows.length * s = (rows.map (fun _ => s)).sum := (mapSum_const _ _).symm
    _ ≤ (rows.map (fun r => (outside.filter (inc r)).length)).sum :=
      mapSum_le _ _ _ rowLower
    _ = (outside.map (fun v => (rows.filter (fun r => inc r v)).length)).sum :=
      transpose_count rows outside inc
    _ ≤ (outside.map (fun _ => delta)).sum := mapSum_le _ _ _ colUpper
    _ = outside.length * delta := mapSum_const _ _

/-- For a positive regular incidence, cancel the regularity degree. -/
theorem regular_le {R V : Type} (rows : List R) (vertices outside : List V)
    (inc : R → V → Bool) (r s delta : Nat) (positive : 0 < delta)
    (rowSize : ∀ x ∈ rows, (vertices.filter (inc x)).length = r)
    (rowLower : ∀ x ∈ rows, s ≤ (outside.filter (inc x)).length)
    (regular : ∀ v ∈ vertices, (rows.filter (fun x => inc x v)).length = delta)
    (subset : outside ⊆ vertices) : vertices.length * s ≤ outside.length * r := by
  have hRow :
      (rows.map (fun x => (vertices.filter (inc x)).length)).sum = rows.length * r := by
    rw [← mapSum_const]
    congr 1
    exact List.map_congr_left rowSize
  have hCol :
      (vertices.map (fun v => (rows.filter (fun x => inc x v)).length)).sum =
        vertices.length * delta := by
    rw [← mapSum_const]
    congr 1
    exact List.map_congr_left regular
  have total : rows.length * r = vertices.length * delta :=
    hRow.symm.trans ((transpose_count rows vertices inc).trans hCol)
  have h := atLeast_mul_le_atMost rows outside inc s delta rowLower
    (fun v hv => by simp only [regular v (subset hv), Nat.le_refl])
  have hm := Nat.mul_le_mul_right r h
  have scaled : delta * (vertices.length * s) ≤ delta * (outside.length * r) := by
    calc
      delta * (vertices.length * s) = (vertices.length * delta) * s := by
        ac_rfl
      _ = (rows.length * r) * s := by rw [total]
      _ ≤ (outside.length * delta) * r := by
        simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm
      _ = delta * (outside.length * r) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left scaled positive

private theorem filterParts {V : Type} (xs : List V) (p : V → Bool) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega

/-- A monochromatic clique of order r meets the exterior of a k-avoiding
seed in at least s vertices whenever k+s≤r+1. -/
theorem clique_exterior_lower {V : Type} {G : Coloring V} {c : Bool}
    {xs : List V} {k s : Nat} (hx : Clique G c xs)
    (outside : V → Bool) (size : k + s ≤ xs.length + 1)
    (seedAvoid : ∀ c ys, Clique G c ys → ys.length = k →
      (∀ v ∈ ys, outside v = false) → False) :
    s ≤ (xs.filter outside).length := by
  let inside := xs.filter (fun v => !outside v)
  have sub : inside.Sublist xs := List.filter_sublist
  have hi : inside.length < k := by
    apply Classical.byContradiction
    intro hn
    let ys := inside.take k
    have hs : ys.Sublist xs := (List.take_sublist _ _).trans sub
    apply seedAvoid c ys
    · refine ⟨List.Pairwise.sublist hs hx.nodup, ?_⟩
      exact fun v hv w hw ne => hx.mono v (hs.subset hv) w (hs.subset hw) ne
    · simp [ys, Nat.min_eq_left (show k ≤ inside.length by omega)]
    · intro v hv
      have h : v ∈ inside := (List.take_sublist _ _).subset hv
      simpa using (List.mem_filter.mp h).2
  have hp := filterParts xs outside
  change (xs.filter outside).length + inside.length = xs.length at hp
  omega

private theorem exterior_count_eq {V : Type} [DecidableEq V] (vertices xs : List V)
    (outside : V → Bool) (hv : vertices.Nodup) (hx : xs.Nodup) (sub : xs ⊆ vertices) :
    ((vertices.filter outside).filter (fun v => xs.contains v)).length =
      (xs.filter outside).length := by
  apply Nat.le_antisymm
  · apply List.Nodup.length_le_of_subset
      (List.Pairwise.sublist (List.filter_sublist.trans List.filter_sublist) hv)
    intro v h
    obtain ⟨hm, hxs⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨by simpa using hxs, (List.mem_filter.mp hm).2⟩
  · apply List.Nodup.length_le_of_subset (List.Pairwise.sublist List.filter_sublist hx)
    intro v h
    obtain ⟨hm, hv⟩ := List.mem_filter.mp h
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨sub hm, hv⟩, by simpa using hm⟩

/-- Every exterior vertex may meet at most delta cliques, without regularity. -/
theorem cliqueExterior_incidence {V : Type} [DecidableEq V] {G : Coloring V}
    (vertices : List V) (cliques : List (List V)) (outside : V → Bool) {k s delta : Nat}
    (hv : vertices.Nodup)
    (family : ∀ xs ∈ cliques, xs ⊆ vertices ∧ k + s ≤ xs.length + 1 ∧
      ∃ c, Clique G c xs)
    (upper : ∀ v ∈ vertices, outside v = true →
      (cliques.filter (fun xs => xs.contains v)).length ≤ delta)
    (seedAvoid : ∀ c ys, Clique G c ys → ys.length = k →
      (∀ v ∈ ys, outside v = false) → False) :
    cliques.length * s ≤ (vertices.filter outside).length * delta := by
  apply atLeast_mul_le_atMost cliques (vertices.filter outside) (fun xs v => xs.contains v) s delta
  · intro xs hm
    obtain ⟨sub, gap, c, hc⟩ := family xs hm
    rw [exterior_count_eq vertices xs outside hv hc.nodup sub]
    exact clique_exterior_lower hc outside gap seedAvoid
  · intro v hm
    obtain ⟨hmem, hout⟩ := List.mem_filter.mp hm
    exact upper v hmem hout

/-- A regular listed family of monochromatic r-cliques forces the exterior
to have size at least s/r times the total vertex count. -/
theorem regularCliqueExterior {V : Type} [DecidableEq V] {G : Coloring V}
    (vertices : List V) (cliques : List (List V)) (outside : V → Bool) {r k s delta : Nat}
    (hv : vertices.Nodup) (positive : 0 < delta) (gap : k + s ≤ r + 1)
    (family : ∀ xs ∈ cliques, xs ⊆ vertices ∧ xs.length = r ∧ ∃ c, Clique G c xs)
    (regular : ∀ v ∈ vertices, (cliques.filter (fun xs => xs.contains v)).length = delta)
    (seedAvoid : ∀ c ys, Clique G c ys → ys.length = k →
      (∀ v ∈ ys, outside v = false) → False) :
    vertices.length * s ≤ (vertices.filter outside).length * r := by
  apply regular_le cliques vertices (vertices.filter outside) (fun xs v => xs.contains v)
    r s delta positive _ _ regular List.filter_sublist.subset
  · intro xs hm
    obtain ⟨sub, hr, c, hc⟩ := family xs hm
    have he := exterior_count_eq vertices xs (fun _ => true) hv hc.nodup sub
    have hall : (xs.filter fun _ => true).length = xs.length :=
      List.length_filter_eq_length_iff.mpr (by simp)
    rw [hall, hr] at he
    simpa using he
  · intro xs hm
    obtain ⟨sub, hr, c, hc⟩ := family xs hm
    rw [exterior_count_eq vertices xs outside hv hc.nodup sub]
    exact clique_exterior_lower hc outside (by simpa [hr] using gap) seedAvoid

/-- Telescope upper bounds for consecutive increments from an arbitrary index,
using a uniform upper bound P for the counts along that interval. -/
theorem telescoping_prefix_bound (M B Q : Nat → Nat) (start n P : Nat)
    (step : ∀ j < n, M (start + j + 1) - M (start + j) ≤
      B (start + j) * Q (start + j))
    (counts : ∀ j < n, Q (start + j) ≤ P) :
    M (start + n) ≤ M start + P * ((List.range n).map (fun j => B (start + j))).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprefix := ih (fun j hj => step j (by omega)) (fun j hj => counts j (by omega))
    have hprod : B (start + n) * Q (start + n) ≤ P * B (start + n) := by
      simpa [Nat.mul_comm] using
        Nat.mul_le_mul_left (B (start + n)) (counts n (Nat.lt_succ_self n))
    have hstep := step n (Nat.lt_succ_self n)
    have hnext : M (start + n + 1) ≤ M (start + n) + P * B (start + n) := by omega
    calc
      M (start + (n + 1)) = M (start + n + 1) := by rw [Nat.add_assoc]
      _ ≤ M (start + n) + P * B (start + n) := hnext
      _ ≤ (M start + P * ((List.range n).map (fun j => B (start + j))).sum) +
          P * B (start + n) := Nat.add_le_add_right hprefix _
      _ = M start + P * ((List.range (n + 1)).map (fun j => B (start + j))).sum := by
        simp [List.range_succ, Nat.mul_add, Nat.add_assoc]

end Erdos77.CliqueIncidence
