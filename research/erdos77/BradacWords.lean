import BradacGeometry

/-! Ordered blue words in Bradač's binary vector/functionals construction. -/

namespace Erdos77.Bradac

open scoped BigOperators Classical

theorem own {p : ℕ} (a : Label p) : a.2.val a.1 = 1 := mem_forms.mp a.2.property _ (by simp)

private def headLabel {p : ℕ} {S : Finset (Vec p)} (v : Vec p)
    (f : ↥(forms (insert v S))) : Label p :=
  ⟨v, ⟨f.val, mem_forms.mpr fun x hx => by
    obtain rfl := Finset.mem_singleton.mp hx
    exact mem_forms.mp f.property _ (Finset.mem_insert_self _ _)⟩⟩

/-- Words read after a prefix whose vectors constitute `S`. Each new
functional must take the value one on all earlier vectors. -/
noncomputable def words {p : ℕ} (k : ℕ) (S : Finset (Vec p)) :
    Finset (Fin k → Label p) := by
  classical
  match k with
  | 0 => exact Finset.univ
  | k+1 => exact Finset.univ.biUnion fun v : Vec p =>
      (forms (insert v S)).attach.biUnion fun f =>
        (words k (insert v S)).image (Fin.cons (headLabel v f))

theorem mem_words {p k : ℕ} (S : Finset (Vec p)) (x : Fin k → Label p)
    (hS : ∀ i v, v ∈ S → (x i).2.val v = 1)
    (h : ∀ i j, j < i → (x i).2.val (x j).1 = 1) : x ∈ words k S := by
  induction k generalizing S with
  | zero => exact Finset.mem_univ _
  | succ k ih =>
    let v := (x 0).1
    have hf : (x 0).2.val ∈ forms (insert v S) := by
      apply mem_forms.mpr
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact own _
      · exact hS _ _ hy
    let f : ↥(forms (insert v S)) := ⟨(x 0).2.val, hf⟩
    change x ∈ Finset.univ.biUnion _
    apply Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨f, Finset.mem_attach _ _, ?_⟩
    apply Finset.mem_image.mpr ⟨fun i => x i.succ, ?_, ?_⟩
    · apply ih
      · intro i y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h _ _ (Fin.succ_pos _)
        · exact hS _ _ hy
      · intro i j hij
        exact h _ _ (Fin.succ_lt_succ_iff.mpr hij)
    · exact Fin.cons_self_tail x

private theorem card_words_succ_le {p : ℕ} (k : ℕ) (S : Finset (Vec p)) :
    (words (k+1) S).card ≤ ∑ v : Vec p,
      (forms (insert v S)).card * (words k (insert v S)).card := by
  classical
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro v _
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _f ∈ (forms (insert v S)).attach, (words k (insert v S)).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp

private theorem choose_drop {p r : ℕ} (h : r < p) :
    p - (r+1) + (p - (r+1)).choose 2 = (p-r).choose 2 := by
  have hd : p-r = (p-(r+1))+1 := by omega
  rw [hd, Nat.choose_succ_succ']
  simp

/-- A prefix of rank `r` has at most `2^((p+1)k + choose (p-r) 2)`
admissible continuations. A step preserving rank has at most `2^p`
label choices. A step increasing rank has at most `2^(2p-r-1)`, with
the extra `p-r-1` bits absorbed by the drop in the binomial term. -/
theorem card_words_le {p : ℕ} (k : ℕ) (S : Finset (Vec p)) :
    (words k S).card ≤ 2^((p+1)*k + (p - rank S).choose 2) := by
  classical
  induction k generalizing S with
  | zero => simpa [words] using (Nat.one_le_pow _ _ (by decide : 0 < 2))
  | succ k ih =>
    let P := (p + 1) * k
    let M := (p - rank S).choose 2
    let F (v : Vec p) := (forms (insert v S)).card * (words k (insert v S)).card
    have bound (v : Vec p) : F v ≤
        2^((p-rank (insert v S)) + (P + (p-rank (insert v S)).choose 2)) := by
      rw [pow_add]
      exact Nat.mul_le_mul (forms_card_le _) (ih _)
    have low : ∑ v ∈ Finset.univ.filter (fun v : Vec p => v ∈ space S), F v ≤
        2^(p + P + M) := by
      calc
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Vec p => v ∈ space S),
            2^((p-rank S) + (P+M)) := by
          apply Finset.sum_le_sum
          intro v hv
          simpa only [rank_insert, if_pos (Finset.mem_filter.mp hv).2, M] using bound v
        _ = _ := by
          simp only [Finset.sum_const, smul_eq_mul, card_filter_space, ← pow_add]
          congr 1
          have := rank_le S
          omega
    have high : ∑ v ∈ Finset.univ.filter (fun v : Vec p => v ∉ space S), F v ≤
        2^(p + P + M) := by
      calc
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Vec p => v ∉ space S), 2^(P+M) := by
          apply Finset.sum_le_sum
          intro v hv
          have hr : rank (insert v S) = rank S+1 := by
            rw [rank_insert, if_neg (Finset.mem_filter.mp hv).2]
          have hl := rank_le (insert v S)
          rw [hr] at hl
          have hc := choose_drop (show rank S < p by omega)
          apply (bound v).trans
          apply Nat.pow_le_pow_right (by decide : 0 < 2)
          rw [hr]
          dsimp [M]
          omega
        _ ≤ (Finset.univ : Finset (Vec p)).card * 2^(P+M) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = _ := by simp [← pow_add, ZMod.card, Nat.add_assoc]
    apply (card_words_succ_le k S).trans
    change ∑ v : Vec p, F v ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Vec p => v ∈ space S)]
    apply (Nat.add_le_add low high).trans
    rw [← Nat.two_mul, ← pow_succ']
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    dsimp [P, M]
    rw [Nat.mul_succ]
    omega

end Erdos77.Bradac
