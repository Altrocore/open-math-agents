import BradacRay
import DiagonalBalance

/-! A finite lower bound on one fixed-sum pair at every sufficiently large
midpoint. Bradač's ordered-polarity construction supplies the Ramsey input. -/

open SimpleGraph Filter
open scoped Topology

namespace Erdos77.BradacBalance

noncomputable def slope : ℝ := 4-2*Real.sqrt 3
noncomputable def shortRatio : ℝ := 2-2*Real.sqrt 3/3

/-- The rounding loss in the finite rank count is at most five bits. -/
theorem log_lower (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ((s:ℝ)-5-(s:ℝ)^2/(2*(t:ℝ))) * Real.log 2 < Real.log (classicalRamsey s t : ℝ) := by
  let p := s-1
  let q := p.choose 2/t
  let a := p-4-q
  have hps : p+1=s := by dsimp [p]; omega
  have hcount := Bradac.explicit_exponent_lower p t (by dsimp [p]; omega) ht
  rw [hps] at hcount
  have hpow : (2:ℝ)^a < (classicalRamsey s t : ℝ) := by exact_mod_cast hcount
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<2^a) hpow
  rw [Real.log_pow] at hlog
  have hround : s ≤ a+5+q := by dsimp [a]; omega
  have hround' : (s:ℝ) ≤ a+5+(q:ℝ) := by exact_mod_cast hround
  have hq := Nat.div_mul_le_self (p.choose 2) t
  have hp2 : 2*(p.choose 2) ≤ s*s := by
    rw [Nat.choose_two_right]
    have h := Nat.div_mul_le_self (p*(p-1)) 2
    have hm : p*(p-1) ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hprod : 2*(q*t) ≤ s*s := (Nat.mul_le_mul_left 2 hq).trans hp2
  have hprod' : 2*((q:ℝ)*t) ≤ (s:ℝ)*(s:ℝ) := by exact_mod_cast hprod
  have htpos : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hquot : (q:ℝ) ≤ (s:ℝ)^2/(2*t) := (le_div_iff₀ (by positivity)).2 (by linarith only [hprod'])
  exact (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ)-5-(s:ℝ)^2/(2*t) ≤ a)
    (Real.log_nonneg (by norm_num))).trans_lt hlog

private theorem ratio_bounds : 3/4 < shortRatio ∧ shortRatio < 1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  dsimp [shortRatio]
  constructor <;> nlinarith

private theorem rounded_slope {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    (hlo : shortRatio*m-1 ≤ s) (hhi : s ≤ shortRatio*m) :
    slope*m-1 ≤ s-s^2/(2*(2*m-s)) := by
  have hr := ratio_bounds
  have hbase : shortRatio^2 = 2*(2-shortRatio)*(shortRatio-slope) := by
    dsimp [shortRatio,slope]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hdif : 0 ≤ shortRatio-slope := by
    dsimp [shortRatio,slope]
    dsimp [shortRatio] at hr
    linarith only [hr.2]
  have hden : 0 < 2*(2*m-s) := by nlinarith [mul_pos (sub_pos.mpr hr.2) hm]
  have hsq : s^2 ≤ (shortRatio*m)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ shortRatio*m+s by linarith)]
  have hcurv : s^2/(2*(2*m-s)) ≤ (shortRatio-slope)*m := by
    apply (div_le_iff₀ hden).2
    calc
      s^2 ≤ (shortRatio*m)^2 := hsq
      _ = (shortRatio-slope)*m*(2*((2-shortRatio)*m)) := by rw [mul_pow,hbase]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdif hm.le)
  linarith

/-- A finite inequality for the actual Ramsey numbers, with an absolute
loss of six bits, at the optimally rounded pair. -/
theorem optimal_pair (m : ℕ) (hm : 4 ≤ m) :
    let s := ⌊shortRatio*m⌋₊
    (slope*m-6)*Real.log 2 < Real.log (classicalRamsey s (2*m-s) : ℝ) := by
  let s := ⌊shortRatio*m⌋₊
  have hr := ratio_bounds
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 ≤ shortRatio*(m:ℝ) := mul_nonneg (by linarith [hr.1]) (Nat.cast_nonneg _)
  have hlo := Nat.lt_floor_add_one (shortRatio*(m:ℝ))
  have hhi : (s:ℝ) ≤ shortRatio*m := Nat.floor_le hpos
  change shortRatio*(m:ℝ) < (s:ℝ)+1 at hlo
  have hs2 : 2 ≤ s := by
    exact_mod_cast (show (2:ℝ) ≤ s by nlinarith [mul_nonneg (sub_nonneg.mpr hr.1.le) (Nat.cast_nonneg m)])
  have hsm : s ≤ m := by
    exact_mod_cast (show (s:ℝ) ≤ m by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (Nat.cast_nonneg m)])
  have h := log_lower s (2*m-s) hs2 (by omega)
  rw [Nat.cast_sub (by omega : s ≤ 2*m), Nat.cast_mul, Nat.cast_ofNat] at h
  have hf := rounded_slope (by linarith : 0<(m:ℝ)) (Nat.cast_nonneg s) (by linarith) hhi
  exact (mul_le_mul_of_nonneg_right (by linarith : slope*(m:ℝ)-6 ≤ s-5-(s:ℝ)^2/(2*(2*m-s)))
    (Real.log_nonneg (by norm_num))).trans_lt h

/-- A subexponential loss on just the optimal ray suffices. -/
theorem liminf_of_optimal_balance
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      let s := ⌊shortRatio*m⌋₊
      Real.log (classicalRamsey s (2*m-s) : ℝ) ≤ Real.log (diagonalRamsey m : ℝ) + ε*m) :
    (2:ℝ)^slope ≤ liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))) atTop := by
  let u := fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))
  have upper : atTop.IsCoboundedUnder (· ≥ ·) u := by
    apply isCoboundedUnder_ge_of_le (f := u) (x := Real.exp (Real.log 4)) (atTop : Filter ℕ)
    intro k
    exact (ramseyRoot_eq_exp_rate k).trans_le (Real.exp_le_exp.mpr (ramseyRate_le_log_four k))
  have lower : atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, (show ∀ᶠ k : ℕ in atTop, 0 ≤ u k from
      Eventually.of_forall (fun k => Real.rpow_nonneg (Nat.cast_nonneg (diagonalRamsey k)) _))⟩
  apply (le_liminf_iff upper lower).2
  intro c hc
  by_cases hc0 : c ≤ 0
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
    exact hc0.trans_lt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hm.trans (le_diagonalRamsey _))) _)
  have hcp : 0 < c := lt_of_not_ge hc0
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.log_lt_iff_lt_exp hcp] at hc
  let ε := (Real.log 2*slope-Real.log c)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (6*Real.log 2/ε)
  filter_upwards [hb ε hε, eventually_ge_atTop (max N 4)] with m hbal hm
  have hm4 := (le_max_right N 4).trans hm
  have hmN : (N:ℝ) ≤ m := by exact_mod_cast (le_max_left N 4).trans hm
  have hslack := (div_lt_iff₀ hε).1 (hN.trans_le hmN)
  have hpair := optimal_pair m hm4
  dsimp only at hpair hbal
  change c < (diagonalRamsey m : ℝ) ^ (1/(m:ℝ))
  rw [ramseyRoot_eq_exp_rate, ← Real.log_lt_iff_lt_exp hcp]
  apply (lt_div_iff₀ (by exact_mod_cast (show 0 < m by omega))).2
  dsimp [ε] at hbal hslack
  linarith only [hpair,hbal,hslack]

/-- The only hypothesis in this result about the prize sequence is the
two-color Diagonal Conjecture of Liang, Radziszowski and Xu. -/
theorem liminf_of_diagonal_conjecture
    (hstep : ∀ s t : ℕ, 3 ≤ s → s ≤ t →
      classicalRamsey (s-1) (t+1) ≤ classicalRamsey s t) :
    (2:ℝ)^slope ≤ liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))) atTop := by
  apply liminf_of_optimal_balance
  intro ε hε
  filter_upwards [eventually_ge_atTop (6:ℕ)] with m hm
  let s := ⌊shortRatio*m⌋₊
  have hr := ratio_bounds
  have hm' : (6:ℝ) ≤ m := by exact_mod_cast hm
  have hlo := Nat.lt_floor_add_one (shortRatio*(m:ℝ))
  change shortRatio*(m:ℝ) < (s:ℝ)+1 at hlo
  have hhi : (s:ℝ) ≤ shortRatio*m := Nat.floor_le (mul_nonneg (by linarith [hr.1]) (Nat.cast_nonneg _))
  have hs3 : 3 ≤ s := by
    exact_mod_cast (show (3:ℝ) ≤ s by nlinarith [mul_nonneg (sub_nonneg.mpr hr.1.le) (Nat.cast_nonneg m)])
  have hsm : s ≤ m := by
    exact_mod_cast (show (s:ℝ) ≤ m by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (Nat.cast_nonneg m)])
  have shift (i : ℕ) (hi : i ≤ m-s) : classicalRamsey (m-i) (m+i) ≤ diagonalRamsey m := by
    induction i with
    | zero => simp [diagonalRamsey]
    | succ i ih => exact (hstep (m-i) (m+i) (by omega) (by omega)).trans (ih (by omega))
  have hmid : classicalRamsey s (2*m-s) ≤ diagonalRamsey m := by
    simpa only [show m-(m-s) = s by omega, show m+(m-s) = 2*m-s by omega] using shift (m-s) le_rfl
  change Real.log (classicalRamsey s (2*m-s) : ℝ) ≤ _
  by_cases hz : classicalRamsey s (2*m-s) = 0
  · rw [hz,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg hε.le (Nat.cast_nonneg _))
  exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (Nat.cast_le.mpr hmid)).trans
    (le_add_of_nonneg_right (mul_nonneg hε.le (Nat.cast_nonneg _)))

/-- A finite tradeoff between the diagonal entry and all the outward moves
in a row of fixed sum. The argument uses actual Ramsey numbers throughout. -/
theorem fixed_sum_tradeoff (m d : ℕ) (hd : d+2 ≤ m) (z : ℝ)
    (hstep : ∀ i : ℕ, i < d →
      Real.log (classicalRamsey (m-(i+1)) (m+(i+1)) : ℝ) ≤
      Real.log (classicalRamsey (m-i) (m+i) : ℝ) + z) :
    ((m:ℝ)/2+d/2-2*(d:ℝ)^2/(m+d)-5)*Real.log 2 - z*d <
      Real.log (diagonalRamsey m : ℝ) := by
  have chain (i : ℕ) (hi : i ≤ d) : Real.log (classicalRamsey (m-i) (m+i) : ℝ) ≤
      Real.log (diagonalRamsey m : ℝ) + z*i := by
    induction i with
    | zero => simp [diagonalRamsey]
    | succ i ih =>
      have horn := hstep i (by omega)
      have hbase := ih (by omega)
      rw [Nat.cast_succ]
      linarith
  have hrow := chain d le_rfl
  have h := log_lower (m-d) (m+d) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : d ≤ m),Nat.cast_add] at h
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : 0 < (m:ℝ)+d := add_pos_of_pos_of_nonneg hm (Nat.cast_nonneg d)
  have heq : (m:ℝ)-d-5-((m:ℝ)-d)^2/(2*(m+d)) =
      (m:ℝ)/2+d/2-2*(d:ℝ)^2/(m+d)-5 := by field_simp; ring
  rw [heq] at h
  linarith

/-- A common outward logarithmic increment strictly below log(2)/2, in an
arbitrarily narrow fixed cone, improves the *actual* lower exponential rate. -/
theorem sqrt_two_lt_liminf_of_outward_steps {z η : ℝ}
    (hz : z < Real.log 2 / 2) (hη : 0 < η)
    (hsteps : ∀ᶠ m : ℕ in atTop, ∀ i : ℕ, (i:ℝ) < η*m →
      Real.log (classicalRamsey (m-(i+1)) (m+(i+1)) : ℝ) ≤
      Real.log (classicalRamsey (m-i) (m+i) : ℝ) + z) :
    Real.sqrt 2 < liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))) atTop := by
  let l := Real.log 2 / 2-z
  have hl : 0 < l := sub_pos.mpr hz
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := min (min η (1/4:ℝ)) (l/(4*Real.log 2))
  have hδ : 0 < δ := lt_min (lt_min hη (by norm_num)) (div_pos hl (by positivity))
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδfour : δ ≤ 1/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hbudget : δ*(4*Real.log 2) ≤ l := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let L := Real.log 2 / 2+l*δ/4
  have hgain : Real.sqrt 2 < Real.exp L := by
    have he := Real.exp_lt_exp.mpr (show Real.log 2 / 2 < L by
      dsimp only [L]; exact lt_add_of_pos_right _ (by positivity))
    rwa [Real.exp_half,Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  apply hgain.trans_le
  refine le_liminf_of_le (f := (atTop : Filter ℕ)) ?_ ?_
  · apply isCoboundedUnder_ge_of_le (x := Real.exp (Real.log 4)) (atTop : Filter ℕ)
    intro k
    exact (ramseyRoot_eq_exp_rate k).trans_le (Real.exp_le_exp.mpr (ramseyRate_le_log_four k))
  obtain ⟨N,hN⟩ := exists_nat_gt ((5*Real.log 2+l/2)/(l*δ/4))
  filter_upwards [hsteps,eventually_ge_atTop (max N 4)] with m hall hm
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast (le_max_right N 4).trans hm
  have hmN : (N:ℝ) ≤ m := by exact_mod_cast (le_max_left N 4).trans hm
  have enough := (div_lt_iff₀ (by positivity : 0 < l*δ/4)).mp (hN.trans_le hmN)
  let d := ⌊δ*m⌋₊
  have hi : (d:ℝ) ≤ δ*m := Nat.floor_le (mul_nonneg hδ.le (Nat.cast_nonneg _))
  have lo := Nat.lt_floor_add_one (δ*(m:ℝ))
  change δ*(m:ℝ) < (d:ℝ)+1 at lo
  have hd : d+2 ≤ m := by
    exact_mod_cast (show (d:ℝ)+2 ≤ m by nlinarith [mul_le_mul_of_nonneg_right hδfour (Nat.cast_nonneg m)])
  have hrow := fixed_sum_tradeoff m d hd z (fun i hi' => hall i
    ((Nat.cast_lt.mpr hi').trans_le (hi.trans (mul_le_mul_of_nonneg_right hδη (Nat.cast_nonneg m)))))
  have den : 0 < (m:ℝ)+d := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have loss : 2*(d:ℝ)^2/((m:ℝ)+d) ≤ 2*δ*d := by
    apply (div_le_iff₀ den).mpr
    have hd0 := Nat.cast_nonneg (α := ℝ) d
    nlinarith only [mul_le_mul_of_nonneg_right hi hd0, mul_nonneg hδ.le (sq_nonneg (d:ℝ))]
  have hloss := mul_le_mul_of_nonneg_right loss h2.le
  have hcap := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α:=ℝ) d)
  have hround := mul_le_mul_of_nonneg_left lo.le hl.le
  rw [ramseyRoot_eq_exp_rate]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (by linarith : (0:ℝ) < m)).2
  dsimp [L]
  have leq : l=Real.log 2/2-z := rfl
  have lprod := congrArg (fun w : ℝ => w*(d:ℝ)) leq
  linarith only [hrow,hloss,hcap,hround,enough,lprod]

/-- At the classical lower endpoint, arbitrarily narrow cones contain
infinitely many outward moves exceeding any prescribed log cost below log(2)/2. -/
theorem frequently_large_outward_step
    (hlim : liminf (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1/(k:ℝ))) atTop ≤ Real.sqrt 2)
    {z η : ℝ} (hz : z < Real.log 2/2) (hη : 0 < η) :
    ∃ᶠ m : ℕ in atTop, ∃ i : ℕ, (i:ℝ) < η*m ∧ 2*i ≤ m ∧
      Real.log (classicalRamsey (m-i) (m+i) : ℝ) + z <
      Real.log (classicalRamsey (m-(i+1)) (m+(i+1)) : ℝ) := by
  by_contra h
  apply (not_lt_of_ge hlim)
  apply sqrt_two_lt_liminf_of_outward_steps hz (lt_min hη (by norm_num : (0:ℝ)<1/2))
  filter_upwards [not_frequently.mp h] with m hm
  intro i hi
  apply le_of_not_gt
  intro hstep
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left η (1/2:ℝ)) (Nat.cast_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right η (1/2:ℝ)) (Nat.cast_nonneg m)
  exact hm ⟨i,hi.trans_le h₁,by exact_mod_cast (show 2*(i:ℝ) ≤ m by linarith only [hi,h₂]),hstep⟩

#print axioms frequently_large_outward_step
#print axioms sqrt_two_lt_liminf_of_outward_steps
#print axioms fixed_sum_tradeoff
#print axioms log_lower
#print axioms optimal_pair
#print axioms liminf_of_optimal_balance
#print axioms liminf_of_diagonal_conjecture
end Erdos77.BradacBalance
