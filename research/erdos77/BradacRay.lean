import BradacRamsey

/-! An explicit fixed-ray consequence of Bradač's construction. -/

namespace Erdos77.Bradac

open SimpleGraph

private theorem label_lower {p : ℕ} (hp : 0 < p) :
    2^(2*(p-1)) ≤ (2^p - 1) * 2^(p-1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp only [Nat.succ_sub_one, two_mul, pow_add]
  apply Nat.mul_le_mul_right
  rw [pow_succ]
  have : 0 < 2^q := by positivity
  omega

/-- A sufficient condition involving only integer exponents for an actual
Ramsey coloring on `2^a` vertices. -/
theorem pow_lt_classicalRamsey {p k a : ℕ} (hp : 0 < p)
    (h : a*k + ((p+1)*k + p.choose 2) < (2*(p-1))*k) :
    2^a < classicalRamsey (p+1) k := by
  apply classicalRamsey_gt_of_words hp
  calc
    _ = 2^(a*k + ((p+1)*k + p.choose 2)) := by simp only [pow_add, pow_mul]
    _ < 2^((2*(p-1))*k) := Nat.pow_lt_pow_right (by decide) h
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (label_lower hp) _

/-- Rounded finite lower bound, valid throughout the near-diagonal range. -/
theorem explicit_exponent_lower (p k : ℕ) (hp : 0 < p) (hk : 2 ≤ k) :
    2^(p-4 - p.choose 2 / k) < classicalRamsey (p+1) k := by
  let q := p.choose 2 / k
  by_cases hq : q+4 ≤ p
  · apply pow_lt_classicalRamsey hp
    have hr := Nat.mod_lt (p.choose 2) (show k > 0 by omega)
    have hd := Nat.mod_add_div (p.choose 2) k
    have hsub : p - 4 - q + q + 4 = p := by omega
    have hpred : p-1 + 1 = p := by omega
    have h1 := congrArg (fun z : ℕ => z*k) hsub
    have h2 := congrArg (fun z : ℕ => z*k) hpred
    change (p-4-q)*k + ((p+1)*k + p.choose 2) < 2*(p-1)*k
    change p.choose 2 % k + k*q = _ at hd
    nlinarith
  · have he : p - 4 - p.choose 2 / k = 0 := by change p-4-q=0; omega
    rw [he, pow_zero]
    let G : SimpleGraph (Fin 1) := ⊥
    have ha : Fintype.card (Fin 1) < p+1 := by simpa using hp
    have hb : Fintype.card (Fin 1) < k := by simpa using (show 1 < k by omega)
    simpa using RamseyCliqueExtensions.card_lt_classicalRamsey G
      (cliqueFree_of_card_lt ha) (cliqueFree_of_card_lt hb)

/-- Every integer ray with `a ≤ 2 b` has a finite lower bound whose
exponent differs from `(a - a²/(2b))n` by at most six. -/
theorem fixed_ray_lower (a b n : ℕ) (hab : a ≤ 2*b) (hs : 2 ≤ a*n) (ht : 2 ≤ b*n) :
    2^(a*(2*b-a)*n/(2*b)-5) < classicalRamsey (a*n) (b*n) := by
  let p := a*n-1
  let q := p.choose 2 / (b*n)
  let A := a*(2*b-a)*n / (2*b)
  have hp : p+1 = a*n := by dsimp [p]; omega
  have hq : 2*(b*n)*q ≤ (a*n)^2 := by
    have h1 := Nat.div_mul_le_self (p.choose 2) (b*n)
    change q*(b*n) ≤ p.choose 2 at h1
    have h2 := Nat.div_mul_le_self (p*(p-1)) 2
    rw [← Nat.choose_two_right] at h2
    have h3 := Nat.mul_le_mul (show p ≤ a*n by omega) (show p-1 ≤ a*n by omega)
    nlinarith
  have hA : 2*(b*n)*A ≤ a*(2*b-a)*n^2 := by
    have h1 := Nat.div_mul_le_self (a*(2*b-a)*n) (2*b)
    change A*(2*b) ≤ a*(2*b-a)*n at h1
    nlinarith [Nat.mul_le_mul_right n h1]
  have he : a*(2*b-a)*n^2 + (a*n)^2 = 2*(b*n)*(a*n) := by
    calc
      _ = ((2*b-a)+a)*(a*n*n) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hab]; ring
  have hsum : A+q ≤ a*n := by
    have bound : 2*(b*n)*(A+q) ≤ 2*(b*n)*(a*n) := by nlinarith
    exact Nat.le_of_mul_le_mul_left bound (by omega)
  have h := explicit_exponent_lower p (b*n) (by omega) ht
  rw [hp] at h
  apply lt_of_le_of_lt _ h
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  change A-5 ≤ p-4-q
  omega

/-- Along the `6:8` ray, the exponent is within four of `15 n / 4` for
every positive integer `n`. -/
theorem six_eight_lower (n : ℕ) (hn : 0 < n) :
    2^(15*n/4 - 3) < classicalRamsey (6*n) (8*n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := 15*(m+1)/4 - 3
  have ha : 4*(a+3) ≤ 15*(m+1) := by dsimp [a]; omega
  have hm := Nat.mul_le_mul_right (m+1) ha
  have hd : 6*(m+1) = (6*m+5)+1 := by omega
  rw [hd]
  apply pow_lt_classicalRamsey (by omega)
  change a*(8*(m+1)) + (((6*m+5)+1)*(8*(m+1)) + (6*m+5).choose 2) <
    2*((6*m+5)-1)*(8*(m+1))
  have hs : 6*m+5-1 = 6*m+4 := by omega
  rw [Nat.choose_two_right, hs]
  have hc := Nat.div_mul_le_self ((6*m+5)*(6*m+4)) 2
  by_cases h0 : m = 0
  · subst m
    decide
  · have : 0 < m := Nat.pos_of_ne_zero h0
    nlinarith

end Erdos77.Bradac
