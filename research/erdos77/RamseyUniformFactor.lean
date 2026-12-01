import ThresholdClone
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-! Maximum order at the classical Ramsey threshold implies the integer
block replacement condition used by the uniform clique factor theorem. -/

open scoped BigOperators Classical
open SimpleGraph

namespace Erdos77.RamseyUniformFactor

open Erdos77.ThresholdClone

variable {V : Type*}

private def redClones (G : SimpleGraph V) (m : V → ℕ) :
    SimpleGraph (Σ v, Fin (m v)) where
  Adj x y := (x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1
  symm := by
    constructor
    intro x y h
    rcases h with ⟨same, diff⟩ | edge
    · exact Or.inl ⟨same.symm, Ne.symm diff⟩
    · exact Or.inr edge.symm
  loopless := by
    constructor
    intro x h
    rcases h with ⟨_, diff⟩ | edge
    · exact diff rfl
    · exact edge.ne rfl

private theorem redClones_redCap {G : SimpleGraph V} {m : V → ℕ} {r : ℕ}
    (feasible : ∀ C : Finset V, G.IsClique (C : Set V) → (∑ v ∈ C, m v) ≤ r)
    (C : Finset (Σ v, Fin (m v))) (hC : (redClones G m).IsClique (C : Set _)) :
    C.card ≤ r := by
  classical
  let P := C.image Sigma.fst
  have hP : G.IsClique (P : Set V) := by
    intro u hu v hv diff
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have edge := hC hx hy (fun h => diff (congrArg Sigma.fst h))
    exact edge.resolve_left (fun h => diff h.1)
  have sub : C ⊆ P.sigma (fun v => (Finset.univ : Finset (Fin (m v)))) := by
    intro x hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hx, Finset.mem_univ _⟩
  calc
    C.card ≤ (P.sigma (fun v => (Finset.univ : Finset (Fin (m v))))).card :=
      Finset.card_le_card sub
    _ = ∑ v ∈ P, m v := by simp
    _ ≤ r := feasible P hP

private theorem redClones_blueCap {G : SimpleGraph V} {m : V → ℕ} {s : ℕ}
    (blue : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → C.card ≤ s)
    (C : Finset (Σ v, Fin (m v))) (hC : (redClones G m)ᶜ.IsClique (C : Set _)) :
    C.card ≤ s := by
  classical
  have inj : Set.InjOn (@Sigma.fst V (fun v => Fin (m v))) (C : Set _) := by
    intro x hx y hy same
    by_contra diff
    have edge := (compl_adj _ _ _).1 (hC hx hy diff)
    exact edge.2 (Or.inl ⟨same, diff⟩)
  have project : Gᶜ.IsClique ((C.image Sigma.fst : Finset V) : Set V) := by
    intro u hu v hv diff
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have edge := (compl_adj _ _ _).1 (hC hx hy (fun h => diff (congrArg Sigma.fst h)))
    exact (compl_adj _ _ _).2 ⟨diff, fun h => edge.2 (Or.inr h)⟩
  simpa only [Finset.card_image_of_injOn inj] using blue _ project

private theorem cliqueFree_of_cap {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (cap : ∀ C : Finset W, H.IsClique (C : Set W) → C.card ≤ k) :
    H.CliqueFree (k + 1) := by
  intro C top
  have bound := cap C top.isClique
  rw [top.card_eq] at bound
  omega

private def Forces (r s n : ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin n), ¬ (H.CliqueFree r ∧ Hᶜ.CliqueFree s)

private theorem forcesRamsey (r s : ℕ) : Forces r s (classicalRamsey r s) := by
  classical
  have eq : classicalRamsey r s = sInf {n | Forces r s n} := by
    simp only [classicalRamsey, graphRamsey, Forces, not_and_or,
      not_cliqueFree_iff_top_isContained]
  rw [eq]
  refine Nat.sInf_mem (s := {n | Forces r s n}) ⟨(s + r).choose s, ?_⟩
  intro H free
  let color (T : Finset (Fin ((s + r).choose s))) := decide (H.IsClique (T : Set _))
  have edgeColor (x y : Fin ((s + r).choose s)) (hxy : x ≠ y) :
      color {x, y} = decide (H.Adj x y) := by simp [color, hxy]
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

/-- Every graph attaining the classical Ramsey extremal order and obeying
both caps admits no profitable integer red block replacement. -/
theorem noProfitableBlowup_of_ramsey [Fintype V] {G : SimpleGraph V} {r s : ℕ}
    (order : Fintype.card V = classicalRamsey (r + 1) (s + 1) - 1)
    (blue : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → C.card ≤ s) :
    NoProfitableBlowup G r := by
  classical
  intro m feasible
  by_contra! larger
  let W := Σ v, Fin (m v)
  let H := redClones G m
  have hc : Fintype.card W = ∑ v, m v := by simp [W, Fintype.card_sigma]
  let R := classicalRamsey (r + 1) (s + 1)
  have le : R ≤ Fintype.card W := by
    rw [hc]
    change Fintype.card V = R - 1 at order
    omega
  let e : Fin R ↪ W := (Fin.castLEEmb le).trans (Fintype.equivFin W).symm.toEmbedding
  let J := H.comap e
  let emb : J ↪g H := SimpleGraph.Embedding.comap e H
  let embc : Jᶜ ↪g Hᶜ := SimpleGraph.Embedding.complEquiv emb
  exact forcesRamsey (r + 1) (s + 1) J
    ⟨(cliqueFree_of_cap (redClones_redCap feasible)).comap emb.isContained,
      (cliqueFree_of_cap (redClones_blueCap blue)).comap embc.isContained⟩

/-- Uniform red clique incidence marginals at the classical Ramsey threshold. -/
theorem uniform_mem_convexHull_of_ramsey [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r s t : ℕ}
    (ht : 2 ≤ t) (hrt : t * (t - 1) ≤ r)
    (order : Fintype.card V = classicalRamsey (r + 1) (s + 1) - 1)
    (red : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ r)
    (blue : ∀ C : Finset V, Gᶜ.IsClique (C : Set V) → C.card ≤ s) :
    (fun _ : V => (t : ℝ) / Fintype.card V) ∈
      convexHull ℝ (incidence '' {C : Finset V | G.IsNClique t C}) :=
  uniform_mem_convexHull ht hrt red (noProfitableBlowup_of_ramsey order blue)

#print axioms noProfitableBlowup_of_ramsey
#print axioms uniform_mem_convexHull_of_ramsey

end Erdos77.RamseyUniformFactor
