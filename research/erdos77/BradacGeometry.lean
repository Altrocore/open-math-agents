import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Binary vectors and functionals for Bradač's ordered graph construction
(arXiv:2605.28793, Section 3). A label is a vector and a functional taking
value one on that vector. Consistent prescribed evaluations on a prefix
form a translate of its annihilator. -/

open Module Submodule
open scoped BigOperators Classical

namespace Erdos77.Bradac

abbrev K := ZMod 2
abbrev Vec (p : ℕ) := Fin p → K
abbrev Form (p : ℕ) := Module.Dual K (Vec p)

noncomputable instance instFormFintype (p : ℕ) : Fintype (Form p) :=
  Fintype.ofInjective (fun f : Form p => (f : Vec p → K)) DFunLike.coe_injective

noncomputable def space {p : ℕ} (S : Finset (Vec p)) : Submodule K (Vec p) :=
  Submodule.span K (S : Set (Vec p))

noncomputable def rank {p : ℕ} (S : Finset (Vec p)) : ℕ := Module.finrank K (space S)

noncomputable def forms {p : ℕ} (S : Finset (Vec p)) : Finset (Form p) := by
  classical
  exact Finset.univ.filter fun f => ∀ x ∈ S, f x = 1

@[simp] theorem mem_forms {p : ℕ} {S : Finset (Vec p)} {f : Form p} :
    f ∈ forms S ↔ ∀ x ∈ S, f x = 1 := by classical simp [forms]

theorem rank_le {p : ℕ} (S : Finset (Vec p)) : rank S ≤ p := by
  simpa [rank] using (space S).finrank_le

theorem rank_insert {p : ℕ} (S : Finset (Vec p)) (x : Vec p) :
    rank (insert x S) = if x ∈ space S then rank S else rank S + 1 := by
  classical
  change finrank K (span K ((insert x S : Finset (Vec p)) : Set (Vec p))) = _
  rw [Finset.coe_insert, span_insert, sup_comm]
  split_ifs with hx
  · change finrank K ↥(space S ⊔ K ∙ x) = _
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)]
    rfl
  · exact Submodule.finrank_sup_span_singleton hx

theorem card_space {p : ℕ} (S : Finset (Vec p)) :
    (space S).carrier.toFinite.toFinset.card = 2 ^ rank S := by
  classical
  rw [← Fintype.card_coe]
  simpa [rank] using (Module.card_eq_pow_finrank (K := K) (V := space S))

theorem card_filter_space {p : ℕ} (S : Finset (Vec p)) :
    (Finset.univ.filter fun x : Vec p => x ∈ space S).card = 2 ^ rank S := by
  convert card_space S using 2
  ext x
  simp

@[simp] theorem rank_empty (p : ℕ) : rank (∅ : Finset (Vec p)) = 0 := by
  change finrank K (span K ((∅ : Finset (Vec p)) : Set (Vec p))) = 0
  rw [Finset.coe_empty, Submodule.span_empty]
  simp

theorem forms_card_eq {p : ℕ} {S : Finset (Vec p)} {f₀ : Form p} (hf : f₀ ∈ forms S) :
    (forms S).card = 2 ^ (p - rank S) := by
  classical
  let W := space S
  have member (f : ↥(forms S)) : f.val - f₀ ∈ W.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hs : W ≤ (f.val - f₀).ker := Submodule.span_le.mpr fun x hx => by
      change (f.val - f₀) x = 0
      rw [LinearMap.sub_apply, mem_forms.mp f.property x hx,
        mem_forms.mp hf x hx, sub_self]
    exact fun x hx => hs hx
  let e : ↥(forms S) ≃ W.dualAnnihilator := {
    toFun := fun f => ⟨f.val-f₀, member f⟩
    invFun := fun g => ⟨g.val+f₀, mem_forms.mpr fun x hx => by
      rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator _).mp g.property x
        (Submodule.subset_span hx), zero_add, mem_forms.mp hf x hx]⟩
    left_inv := fun f => by ext1; exact sub_add_cancel _ _
    right_inv := fun g => by ext1; exact add_sub_cancel_right _ _ }
  have h : rank S + finrank K W.dualAnnihilator = p := by
    simpa [rank, W] using Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hdim : finrank K W.dualAnnihilator = p - rank S := by omega
  calc
    (forms S).card = Fintype.card W.dualAnnihilator := (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
    _ = (Fintype.card K) ^ finrank K W.dualAnnihilator := Module.card_eq_pow_finrank (K := K)
    _ = 2 ^ (p-rank S) := by rw [ZMod.card, hdim]

theorem forms_card_le {p : ℕ} (S : Finset (Vec p)) :
    (forms S).card ≤ 2 ^ (p - rank S) := by
  rcases (forms S).eq_empty_or_nonempty with h | ⟨f,h⟩
  · simp [h]
  · exact (forms_card_eq h).le

abbrev Label (p : ℕ) := (v : Vec p) × ↥(forms {v})

theorem card_labels {p : ℕ} :
    Fintype.card (Label p) = (2^p - 1) * 2^(p-1) := by
  classical
  rw [Fintype.card_sigma, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Vec p))]
  have hz : forms ({0} : Finset (Vec p)) = ∅ := by ext f; simp
  simp only [Fintype.card_coe, hz, Finset.card_empty, add_zero]
  calc
    _ = ∑ _v ∈ (Finset.univ.erase (0 : Vec p)), 2 ^ (p-1) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hne := (Finset.mem_erase.mp hv).1
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hne
      have hc := forms_card_eq (p := p) (S := {v}) (f₀ := f) (by simpa using hf)
      have hv : rank {v} = 1 := by
        change finrank K (span K (({v} : Finset (Vec p)) : Set (Vec p))) = 1
        rw [Finset.coe_singleton, finrank_span_singleton hne]
      simpa [hv] using hc
    _ = _ := by simp [Finset.card_erase_of_mem, ZMod.card]

end Erdos77.Bradac
