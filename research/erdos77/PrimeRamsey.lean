import PrimeCritical
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-! The extremal order and the one-vertex maximality hypothesis for the
ordinary off-diagonal Ramsey numbers. -/

namespace Erdos77.PrimeRamsey

open SimpleGraph Erdos77.PrimeMarkers Erdos77.PrimeCritical

/-- Bounding every finite clique by `k` is equivalent to excluding a clique
of exactly `k + 1` vertices. -/
theorem cliqueCap_iff_cliqueFree_succ {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    CliqueCap G k ↔ G.CliqueFree (k + 1) := by
  constructor
  · intro cap S hS
    have bound := cap S hS.isClique
    rw [hS.card_eq] at bound
    omega
  · intro free S hS
    by_contra! large
    exact free.mono large S ⟨hS, rfl⟩

private def Forces (r s n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree r ∧ Gᶜ.CliqueFree s)

private theorem eq_sInf (r s : ℕ) :
    classicalRamsey r s = sInf {n | Forces r s n} := by
  classical
  simp only [classicalRamsey, graphRamsey, Forces, not_and_or,
    not_cliqueFree_iff_top_isContained]

private theorem forces_choose (r s : ℕ) : Forces r s ((s + r).choose s) := by
  classical
  intro G free
  let color (T : Finset (Fin ((s + r).choose s))) := decide (G.IsClique (T : Set _))
  have edgeColor (x y : Fin ((s + r).choose s)) (hxy : x ≠ y) :
      color {x, y} = decide (G.Adj x y) := by simp [color, hxy]
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose s r color Finset.univ (by simp) with
    ⟨T, _, size, mono⟩ | ⟨T, _, size, mono⟩
  · apply free.2 T
    refine ⟨?_, size⟩
    intro x hx y hy hxy
    have bits := mono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [edgeColor x y hxy] at bits
    exact ⟨hxy, of_decide_eq_false bits⟩
  · apply free.1 T
    refine ⟨?_, size⟩
    intro x hx y hy hxy
    have bits := mono {x, y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      (by simp [hxy])
    rw [edgeColor x y hxy] at bits
    exact of_decide_eq_true bits

private theorem forces_ramsey (r s : ℕ) : Forces r s (classicalRamsey r s) := by
  rw [eq_sInf]
  exact Nat.sInf_mem (s := {n | Forces r s n}) ⟨_, forces_choose r s⟩

/-- At `R(r,s) - 1` there is a coloring attaining both caps, and adding one
vertex forces a violation in every coloring of the enlarged vertex set. -/
theorem classicalRamsey_extremal (r s : ℕ) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Fin (classicalRamsey r s - 1)) ∧
    MaxOrder (Fin (classicalRamsey r s - 1)) (r - 1) (s - 1) ∧
    ∃ G : SimpleGraph (Fin (classicalRamsey r s - 1)),
      CliqueCap G (r - 1) ∧ CliqueCap Gᶜ (s - 1) := by
  classical
  let R := classicalRamsey r s
  have force : Forces r s R := forces_ramsey r s
  have lower : 3 ≤ R := by
    by_contra! small
    have redSmall : Fintype.card (Fin R) < r := by simpa using (show R < r by omega)
    have blueSmall : Fintype.card (Fin R) < s := by simpa using (show R < s by omega)
    exact force ⊥ ⟨cliqueFree_of_card_lt redSmall, cliqueFree_of_card_lt blueSmall⟩
  have cap_iff {V : Type} (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
      CliqueCap G (k - 1) ↔ G.CliqueFree k := by
    rw [cliqueCap_iff_cliqueFree_succ, Nat.sub_add_cancel hk]
  change Nonempty (Fin (R - 1)) ∧ MaxOrder (Fin (R - 1)) (r - 1) (s - 1) ∧ _
  refine ⟨⟨⟨0, by omega⟩⟩, ?_, ?_⟩
  · intro H caps
    let e : Option (Fin (R - 1)) ≃ Fin R := Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_option, Fintype.card_fin]
      omega)
    let G := H.comap e.symm
    let emb : G ↪g H := SimpleGraph.Embedding.comap e.symm.toEmbedding H
    let embc : Gᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv emb
    apply force G
    exact ⟨CliqueFree.comap emb.isContained ((cap_iff H r (by omega)).mp caps.1),
      CliqueFree.comap embc.isContained ((cap_iff Hᶜ s (by omega)).mp caps.2)⟩
  · have below : ¬ Forces r s (R - 1) := by
      intro h
      have le : R ≤ R - 1 := by
        change classicalRamsey r s ≤ _
        rw [eq_sInf]
        exact Nat.sInf_le (s := {n | Forces r s n}) h
      omega
    unfold Forces at below
    push Not at below
    obtain ⟨G, red, blue⟩ := below
    exact ⟨G, (cap_iff G r (by omega)).mpr red, (cap_iff Gᶜ s (by omega)).mpr blue⟩

end Erdos77.PrimeRamsey
