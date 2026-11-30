import PrimeMarkers
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Option

/-! Extremal Ramsey colorings support both clique caps at every vertex, and
both colors have an edge across every nontrivial cut. -/

namespace Erdos77.PrimeCritical

open SimpleGraph Erdos77.PrimeMarkers

variable {V : Type*}

/-- No coloring on the vertices `V` together with one new vertex respects both caps. -/
def MaxOrder (V : Type*) (a b : ℕ) : Prop :=
  ∀ H : SimpleGraph (Option V), ¬ (CliqueCap H a ∧ CliqueCap Hᶜ b)

theorem maxOrder_swap {a b : ℕ} (maximal : MaxOrder V a b) : MaxOrder V b a := by
  intro H hH
  exact maximal Hᶜ ⟨hH.2, by simpa using hH.1⟩

private def extend (G : SimpleGraph V) (P : Set V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some w | some w, none => w ∈ P
    | some u, some v => G.Adj u v
  symm := by
    constructor
    rintro (_ | u) (_ | v) h <;> first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (_ | u)
    · exact id
    · exact G.irrefl

private theorem extend_compl (G : SimpleGraph V) (P : Set V) :
    (extend G P)ᶜ = extend Gᶜ Pᶜ := by
  ext (_ | u) (_ | v) <;> simp [extend, SimpleGraph.compl_adj]

private theorem cap_extend {G : SimpleGraph V} {P : Set V} {k : ℕ}
    (cap : CliqueCap G k)
    (inside : ∀ S : Finset V, G.IsClique (S : Set V) → (∀ w ∈ S, w ∈ P) → S.card < k) :
    CliqueCap (extend G P) k := by
  intro S hS
  have old : G.IsClique (S.eraseNone : Set V) := by
    intro u hu v hv huv
    exact hS (Finset.mem_eraseNone.mp hu) (Finset.mem_eraseNone.mp hv) (Option.some_injective _ |>.ne huv)
  by_cases hz : none ∈ S
  · have hs := inside S.eraseNone old (fun w hw ↦ hS hz (Finset.mem_eraseNone.mp hw) (by simp))
    have hc := Finset.card_eraseNone_of_mem hz
    omega
  · simpa [Finset.card_eraseNone_of_not_mem hz] using cap S.eraseNone old

private theorem lt_cap_of_join {G : SimpleGraph V} {k : ℕ} (cap : CliqueCap G k)
    {S : Finset V} (hS : G.IsClique (S : Set V)) {v : V} (join : ∀ w ∈ S, G.Adj v w) :
    S.card < k := by
  classical
  have hv : v ∉ S := fun h ↦ G.irrefl (join v h)
  have hc := cap (insert v S) (by
    rw [Finset.coe_insert]
    exact hS.insert (fun w hw _ ↦ join w hw))
  rw [Finset.card_insert_of_notMem hv] at hc
  omega

/-- Red saturation at an arbitrary vertex, obtained by adjoining a red twin. -/
theorem red_support {G : SimpleGraph V} {a b : ℕ} (maximal : MaxOrder V a b)
    (red : CliqueCap G a) (blue : CliqueCap Gᶜ b) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ G.IsClique (S : Set V) ∧ S.card = a := by
  classical
  by_contra missing
  let P : Set V := {w | w = v ∨ G.Adj v w}
  apply maximal (extend G P)
  constructor
  · apply cap_extend red
    intro S hS hP
    by_cases hv : v ∈ S
    · have hu := red S hS
      exact lt_of_le_of_ne hu (fun e ↦ missing ⟨S, hv, hS, e⟩)
    · apply lt_cap_of_join red hS (v := v)
      intro w hw
      exact (hP w hw).resolve_left (fun he ↦ hv (he ▸ hw))
  · rw [extend_compl]
    apply cap_extend blue
    intro S hS hP
    apply lt_cap_of_join blue hS (v := v)
    intro w hw
    have h : ¬ (w = v ∨ G.Adj v w) := hP w hw
    exact ⟨fun e ↦ h (Or.inl e.symm), fun e ↦ h (Or.inr e)⟩

theorem blue_support {G : SimpleGraph V} {a b : ℕ} (maximal : MaxOrder V a b)
    (red : CliqueCap G a) (blue : CliqueCap Gᶜ b) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ Gᶜ.IsClique (S : Set V) ∧ S.card = b :=
  red_support (maxOrder_swap maximal) blue (by simpa using red) v


private theorem clique_prior {G : SimpleGraph V} {u v : V} {S : Finset V}
    (hc : (G ⊔ edge u v).IsClique (S : Set V)) (omits : ¬ (u ∈ S ∧ v ∈ S)) :
    G.IsClique (S : Set V) := by
  intro x hx y hy hxy
  rcases hc hx hy hxy with h | h
  · exact h
  · rcases ((edge_adj u v x y).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (omits ⟨hx, hy⟩).elim
    · exact (omits ⟨hy, hx⟩).elim

/-- Every nontrivial cut has a red edge. The bound `2 ≤ a` allows a new red pair
across the cut during the construction. -/
theorem red_crosses {G : SimpleGraph V} {a b : ℕ} (maximal : MaxOrder V a b)
    (red : CliqueCap G a) (blue : CliqueCap Gᶜ b) (ha : 2 ≤ a)
    (A : Set V) (left : A.Nonempty) (right : Aᶜ.Nonempty) :
    ∃ u ∈ A, ∃ v ∉ A, G.Adj u v := by
  classical
  by_contra missing
  have cut {w z : V} (hw : w ∈ A) (hz : z ∉ A) : ¬ G.Adj w z :=
    fun h ↦ missing ⟨w, hw, z, hz, h⟩
  obtain ⟨u, hu⟩ := left
  obtain ⟨v, hv⟩ := right
  change v ∉ A at hv
  have huv : u ≠ v := fun e ↦ hv (e ▸ hu)
  let H := G ⊔ edge u v
  let P : Set V := {w | G.Adj u w ∨ G.Adj v w}
  have hnew : H.Adj u v := Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  have uout : u ∉ P := by
    rintro (h | h)
    · exact G.irrefl h
    · exact cut hu hv h.symm
  have alone {w : V} (hwu : w ≠ u) (hwv : w ≠ v) (h₁ : H.Adj u w) (h₂ : H.Adj v w) :
      False := by
    have old₁ : G.Adj u w := h₁.resolve_right (fun e ↦ by
      rcases ((edge_adj u v u w).mp e).1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact hwv h
      · exact huv h)
    have old₂ : G.Adj v w := h₂.resolve_right (fun e ↦ by
      rcases ((edge_adj u v v w).mp e).1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact huv h.symm
      · exact hwu h)
    by_cases hw : w ∈ A
    · exact cut hw hv old₂.symm
    · exact cut hu hw old₁
  have redH : CliqueCap H a := by
    intro S hS
    by_cases hs : u ∈ S ∧ v ∈ S
    · have sub : S ⊆ {u, v} := by
        intro w hw
        by_cases hwu : w = u
        · simp [hwu]
        by_cases hwv : w = v
        · simp [hwv]
        exact (alone hwu hwv (hS hs.1 hw (Ne.symm hwu)) (hS hs.2 hw (Ne.symm hwv))).elim
      have hcard := Finset.card_le_card sub
      simpa [huv] using hcard.trans (by simpa [huv] using ha : ({u, v} : Finset V).card ≤ a)
    · exact red S (clique_prior hS hs)
  have bluePrior {S : Finset V} (hc : Hᶜ.IsClique (S : Set V)) : Gᶜ.IsClique (S : Set V) := by
    intro w hw z hz hwz
    exact ⟨hwz, fun h ↦ (hc hw hz hwz).2 (Or.inl h)⟩
  apply maximal (extend H P)
  constructor
  · apply cap_extend redH
    intro S hS hP
    have prior := clique_prior hS (fun h ↦ uout (hP u h.1))
    by_cases allLeft : ∀ w ∈ S, w ∈ A
    · apply lt_cap_of_join red prior (v := u)
      intro w hw
      exact (hP w hw).resolve_right (fun h ↦ cut (allLeft w hw) hv h.symm)
    · push Not at allLeft
      obtain ⟨z, hz, hzA⟩ := allLeft
      apply lt_cap_of_join red prior (v := v)
      intro w hw
      have hwA : w ∉ A := by
        intro hwA
        have hwz : w ≠ z := fun e ↦ hzA (e ▸ hwA)
        exact cut hwA hzA (prior hw hz hwz)
      exact (hP w hw).resolve_left (cut hu hwA)
  · rw [extend_compl]
    apply cap_extend (fun S hc ↦ blue S (bluePrior hc))
    intro S hS hP
    have omits : ¬ (u ∈ S ∧ v ∈ S) := fun h ↦ (hS h.1 h.2 huv).2 hnew
    by_cases hs : u ∈ S
    · apply lt_cap_of_join blue (bluePrior hS) (v := v)
      intro w hw
      exact ⟨fun e ↦ omits ⟨hs, e ▸ hw⟩, fun h ↦ hP w hw (Or.inr h)⟩
    · apply lt_cap_of_join blue (bluePrior hS) (v := u)
      intro w hw
      exact ⟨fun e ↦ hs (e ▸ hw), fun h ↦ hP w hw (Or.inl h)⟩

theorem blue_crosses {G : SimpleGraph V} {a b : ℕ} (maximal : MaxOrder V a b)
    (red : CliqueCap G a) (blue : CliqueCap Gᶜ b) (hb : 2 ≤ b)
    (A : Set V) (left : A.Nonempty) (right : Aᶜ.Nonempty) :
    ∃ u ∈ A, ∃ v ∉ A, Gᶜ.Adj u v :=
  red_crosses (maxOrder_swap maximal) blue (by simpa using red) hb A left right

private theorem preconnected_of_crosses {G : SimpleGraph V}
    (crosses : ∀ A : Set V, A.Nonempty → Aᶜ.Nonempty → ∃ u ∈ A, ∃ v ∉ A, G.Adj u v) :
    G.Preconnected := by
  intro u v
  by_contra h
  let A : Set V := {w | G.Reachable u w}
  obtain ⟨w, hw, z, hz, hwz⟩ := crosses A ⟨u, Reachable.refl _⟩ ⟨v, h⟩
  exact hz ((show G.Reachable u w from hw).trans hwz.reachable)

theorem both_connected [Nonempty V] {G : SimpleGraph V} {a b : ℕ} (maximal : MaxOrder V a b)
    (red : CliqueCap G a) (blue : CliqueCap Gᶜ b) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    G.Connected ∧ Gᶜ.Connected :=
  ⟨⟨preconnected_of_crosses (red_crosses maximal red blue ha)⟩,
   ⟨preconnected_of_crosses (blue_crosses maximal red blue hb)⟩⟩

end Erdos77.PrimeCritical
