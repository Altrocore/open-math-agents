import Mathlib.Tactic

/-! Finite union estimate for label samples with replacement. -/

namespace Erdos77.Bradac

open scoped BigOperators Classical

/-- At most `N^k` injections can expose a forbidden ordered word. Each
injection fixes precisely `k` independent labels. -/
theorem exists_word_avoiding {L : Type*} [Fintype L] {N k : ℕ}
    (hk : k ≤ N) (hL : 0 < Fintype.card L) (B : Finset (Fin k → L))
    (h : N^k * B.card < (Fintype.card L)^k) :
    ∃ x : Fin N → L, ∀ e : Fin k ↪ Fin N, x ∘ e ∉ B := by
  classical
  let event (e : Fin k ↪ Fin N) := Finset.univ.filter fun x : Fin N → L => x ∘ e ∈ B
  have hc (e : Fin k ↪ Fin N) :
      (event e).card ≤ B.card * (Fintype.card L)^(N-k) := by
    let C := {j : Fin N // j ∉ Set.range e}
    let split (x : ↥(event e)) : ↥B × (C → L) :=
      (⟨x.val ∘ e, (Finset.mem_filter.mp x.property).2⟩, fun j => x.val j.val)
    have hi : Function.Injective split := by
      intro x y hxy
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        exact congrFun (congrArg (fun z : ↥B × (C → L) => z.1.val) hxy) i
      · exact congrFun (congrArg (fun z : ↥B × (C → L) => z.2) hxy) ⟨j, hj⟩
    have cr : Fintype.card C = N-k := by
      change Fintype.card {j : Fin N // ¬ j ∈ Set.range e} = _
      rw [Fintype.card_subtype_compl, Fintype.card_range e]
      simp
    have hc := Fintype.card_le_of_injective split hi
    simpa [Fintype.card_fun, cr] using hc
  have hcE : Fintype.card (Fin k ↪ Fin N) ≤ N^k := by
    simpa [Fintype.card_fun] using
      Fintype.card_le_of_injective (fun e : Fin k ↪ Fin N => (e : Fin k → Fin N))
        DFunLike.coe_injective
  let E := Finset.univ.biUnion event
  have upper : E.card ≤ (N^k * B.card) * (Fintype.card L)^(N-k) := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _e : Fin k ↪ Fin N, B.card * (Fintype.card L)^(N-k) :=
        Finset.sum_le_sum fun e _ => hc e
      _ ≤ _ := by
        simpa [Nat.mul_assoc] using
          Nat.mul_le_mul_right (B.card * (Fintype.card L)^(N-k)) hcE
  have lt : E.card < (Finset.univ : Finset (Fin N → L)).card := by
    apply upper.trans_lt
    calc
      _ < (Fintype.card L)^k * (Fintype.card L)^(N-k) :=
        Nat.mul_lt_mul_of_pos_right h (pow_pos hL _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk]; simp
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  refine ⟨x, fun e he => hx ?_⟩
  exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩

end Erdos77.Bradac
