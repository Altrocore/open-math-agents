import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! The greatest-priority defect of a newly red clique and an original blue
clique that selected it. Priorities and eligibility belong to unordered edges. -/

open SimpleGraph

namespace Erdos77.PriorityRepair

variable {V P : Type*} [DecidableEq V] {G H : SimpleGraph V} {S C : Finset V}

private theorem no_three_bits (a b c : Bool) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Once the red clique and the original blue clique share an edge, a third
common vertex would require three pairwise different cut bits. -/
theorem intersection_eq_endpoints (bit : V → Bool)
    (hcut : ∀ x y, Gᶜ.Adj x y → H.Adj x y → bit x ≠ bit y)
    (hS : H.IsClique (S : Set V)) (hC : Gᶜ.IsClique (C : Set V))
    {x y : V} (hxy : x ≠ y) (hxS : x ∈ S) (hyS : y ∈ S)
    (hxC : x ∈ C) (hyC : y ∈ C) :
    S ∩ C = {x, y} := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hvS, hvC⟩
    by_contra! h
    exact no_three_bits (bit v) (bit x) (bit y)
      (hcut v x (hC hvC hxC h.1) (hS hvS hxS h.1))
      (hcut v y (hC hvC hyC h.2) (hS hvS hyS h.2))
      (hcut x y (hC hxC hyC hxy) (hS hxS hyS hxy))
  · rintro (rfl | rfl)
    · exact ⟨hxS, hxC⟩
    · exact ⟨hyS, hyC⟩

variable [LinearOrder P]

/-- A blue clique selects an eligible crossing edge of minimum priority
among its eligible crossing edges, subject to the priority cutoff. -/
def Selects (G : SimpleGraph V) (bit : V → Bool) (eligible : Sym2 V → Prop)
    (priority : Sym2 V → P) (q : P) (k : ℕ) (C : Finset V) (x y : V) : Prop :=
  Gᶜ.IsNClique k C ∧ x ∈ C ∧ y ∈ C ∧ bit x ≠ bit y ∧ eligible s(x, y) ∧
    priority s(x, y) ≤ q ∧
      ∀ u ∈ C, ∀ v ∈ C, bit u ≠ bit v → eligible s(u, v) →
        priority s(x, y) ≤ priority s(u, v)

/-- If every moved edge was selected, a red candidate with an original blue
edge supplies one edge satisfying both priority bounds on cliques whose only
common vertices are its endpoints. Ties are allowed. -/
theorem exists_max_defect_min_support (bit : V → Bool) (eligible : Sym2 V → Prop)
    (priority : Sym2 V → P) (q : P) (k : ℕ)
    (hselected : ∀ u v, Gᶜ.Adj u v → H.Adj u v →
      ∃ T : Finset V, Selects G bit eligible priority q k T u v)
    (hS : H.IsClique (S : Set V)) (hold : ¬ G.IsClique (S : Set V)) :
    ∃ x ∈ S, ∃ y ∈ S, Gᶜ.Adj x y ∧
      (∀ u ∈ S, ∀ v ∈ S, Gᶜ.Adj u v → priority s(u, v) ≤ priority s(x, y)) ∧
      ∃ C : Finset V, Selects G bit eligible priority q k C x y ∧ S ∩ C = {x, y} := by
  classical
  let defects := (S ×ˢ S).filter (fun e : V × V => Gᶜ.Adj e.1 e.2)
  have mem_defects (u v : V) : (u, v) ∈ defects ↔ (u ∈ S ∧ v ∈ S) ∧ Gᶜ.Adj u v := by
    simp only [defects, Finset.mem_filter, Finset.mem_product]
  obtain ⟨a, b, hab, hmissing⟩ := (G.not_isClique_iff).mp hold
  have hblue : Gᶜ.Adj a b := (G.compl_adj a b).mpr ⟨fun h => hab (Subtype.ext h), hmissing⟩
  have hne : defects.Nonempty :=
    ⟨(a.val, b.val), (mem_defects _ _).mpr ⟨⟨a.property, b.property⟩, hblue⟩⟩
  obtain ⟨⟨x, y⟩, hmember, hmax⟩ :=
    defects.exists_max_image (fun e : V × V => priority s(e.1, e.2)) hne
  obtain ⟨⟨hxS, hyS⟩, hxy⟩ := (mem_defects x y).mp hmember
  obtain ⟨C, hC⟩ := hselected x y hxy (hS hxS hyS hxy.ne)
  refine ⟨x, hxS, y, hyS, hxy, ?_, C, hC, ?_⟩
  · intro u hu v hv huv
    exact hmax (u, v) ((mem_defects u v).mpr ⟨⟨hu, hv⟩, huv⟩)
  · have hcut (u v : V) (huv : Gᶜ.Adj u v) (hred : H.Adj u v) : bit u ≠ bit v := by
      obtain ⟨T, hT⟩ := hselected u v huv hred
      exact hT.2.2.2.1
    exact intersection_eq_endpoints bit hcut hS hC.1.1 hxy.ne hxS hyS hC.2.1 hC.2.2.1

#print axioms intersection_eq_endpoints
#print axioms exists_max_defect_min_support

end Erdos77.PriorityRepair
