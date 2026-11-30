import BradacWords
import BradacSampling
import RamseyCliqueExtensions

/-! The finite Bradač lower bound on the classical off-diagonal Ramsey numbers. -/

namespace Erdos77.Bradac

open scoped BigOperators Classical
open SimpleGraph

/-- A red sequence adds a linearly independent vector at each step. -/
theorem rank_add_length_le {p k : ℕ} (S : Finset (Vec p)) (x : Fin k → Label p)
    (hS : ∀ i v, v ∈ S → (x i).2.val v = 0)
    (h : ∀ i j, j < i → (x i).2.val (x j).1 = 0) : rank S + k ≤ p := by
  induction k generalizing S with
  | zero => simpa using rank_le S
  | succ k ih =>
    let v := (x 0).1
    have hz : space S ≤ (x 0).2.val.ker :=
      Submodule.span_le.mpr fun y hy => hS _ _ hy
    have outside : v ∉ space S := by
      intro hv
      have z : (x 0).2.val v = 0 := hz hv
      have o : (x 0).2.val v = 1 := own _
      exact zero_ne_one (z.symm.trans o)
    have step := ih (insert v S) (fun i => x i.succ) (by
      intro i y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h _ _ (Fin.succ_pos _)
      · exact hS _ _ hy) (fun i j hj => h _ _ (Fin.succ_lt_succ_iff.mpr hj))
    rw [rank_insert, if_neg outside] at step
    omega

/-- For earlier `i` and later `j`, the functional belonging to `j` tests the vector of `i`. -/
def graph {p N : ℕ} (x : Fin N → Label p) : SimpleGraph (Fin N) where
  Adj i j := (i < j ∧ (x j).2.val (x i).1 = 0) ∨ (j < i ∧ (x i).2.val (x j).1 = 0)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ => by simp⟩

theorem graph_cliqueFree {p N : ℕ} (x : Fin N → Label p) : (graph x).CliqueFree (p+1) := by
  intro S hS
  let e := S.orderEmbOfFin hS.card_eq
  have step := rank_add_length_le ∅ (x ∘ e) (by simp) (by
    intro i j hj
    have hji := e.strictMono hj
    have edge := hS.isClique (S.orderEmbOfFin_mem _ j) (S.orderEmbOfFin_mem _ i) hji.ne
    exact (edge.resolve_right fun z => hji.not_gt z.1).2)
  simp at step

private theorem binary {x : K} : x ≠ 0 → x = 1 := by
  have h : ∀ x : K, x ≠ 0 → x = 1 := by decide
  exact h x

theorem classicalRamsey_gt_of_words {p N k : ℕ} (hp : 0 < p)
    (h : N^k * 2^((p+1)*k + p.choose 2) < ((2^p-1)*2^(p-1))^k) :
    N < classicalRamsey (p+1) k := by
  classical
  have hcard : 0 < Fintype.card (Label p) := by
    rw [card_labels]
    have he : 1 < 2^p := one_lt_pow₀ (by decide) (by omega)
    exact Nat.mul_pos (by omega) (by positivity)
  have avoid : ∃ x : Fin N → Label p, ∀ e : Fin k ↪ Fin N, x ∘ e ∉ words k ∅ := by
    by_cases hk : k ≤ N
    · apply exists_word_avoiding hk hcard
      rw [card_labels]
      exact (Nat.mul_le_mul_left _ (by simpa using
        (card_words_le (p := p) k ∅))).trans_lt h
    · obtain ⟨a⟩ := Fintype.card_pos_iff.mp hcard
      refine ⟨fun _ => a, fun e => ?_⟩
      exact (hk (by simpa using Fintype.card_le_of_embedding e)).elim
  obtain ⟨x, hx⟩ := avoid
  have blue : (graph x)ᶜ.CliqueFree k := by
    intro S hS
    let e := S.orderEmbOfFin hS.card_eq
    apply hx e.toEmbedding
    apply mem_words _ _ (by simp)
    intro i j hj
    have hji := e.strictMono hj
    have edge := hS.isClique (S.orderEmbOfFin_mem _ j) (S.orderEmbOfFin_mem _ i) hji.ne
    exact binary fun z => edge.2 (Or.inl ⟨hji, z⟩)
  simpa using RamseyCliqueExtensions.card_lt_classicalRamsey (graph x) (graph_cliqueFree x) blue

end Erdos77.Bradac
