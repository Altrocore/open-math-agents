import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform multiplicative approximation by powers of two and bounded powers of three. -/

namespace RamseyGrowth

def SmoothBrackets : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ J : ℕ, ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∃ t j : ℕ, T ≤ t ∧ j ≤ J ∧ 2^t * 3^j ≤ n ∧
      (n : ℝ) ≤ ρ * ((2^t * 3^j : ℕ) : ℝ)) ∧
    (∃ t j : ℕ, T ≤ t ∧ j ≤ J ∧ 3^j * n ≤ 2^t ∧
      ((2^t : ℕ) : ℝ) ≤ ρ * ((3^j * n : ℕ) : ℝ))

private theorem irrational_log_ratio : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hqpos : (0 : ℝ) < q := hq.symm ▸ div_pos h3 h2
  have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hqpos)
  have hcast : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  rw [Rat.cast_def, div_eq_div_iff hd h2.ne'] at hq
  have he : (2 : ℝ) ^ q.num.toNat = (3 : ℝ) ^ q.den := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hcast]
    linarith
  have hn : (2 : ℕ) ^ q.num.toNat = 3 ^ q.den := by exact_mod_cast he
  have hp : 0 < q.num.toNat := by omega
  have hdvd : 2 ∣ (3 : ℕ) ^ q.den := hn ▸ dvd_pow_self 2 hp.ne'
  have := Nat.prime_two.dvd_of_dvd_pow hdvd
  norm_num at this

private theorem small_step {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℤ, 0 < a * Real.log 2 + b * Real.log 3 ∧
      a * Real.log 2 + b * Real.log 3 < ε := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr irrational_log_ratio
  obtain ⟨x, hx, hx0, hxε⟩ := hd.exists_between hε
  have hre : ∃ a b : ℤ, x = a * Real.log 2 + b * Real.log 3 := by
    clear hx0 hxε
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases Set.mem_insert_iff.mp hy with h | h
      · exact ⟨0, 1, by simp [h]⟩
      · exact ⟨1, 0, by simp [Set.mem_singleton_iff.mp h]⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,b,rfl⟩ := hx
      obtain ⟨c,d,rfl⟩ := hy
      exact ⟨a+c,b+d,by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨a,b,rfl⟩ := hx
      exact ⟨-a,-b,by push_cast; ring⟩
  obtain ⟨a,b,rfl⟩ := hre
  exact ⟨a,b,hx0,hxε⟩

/-- A bounded set of ternary exponents gives a one-sided net on the whole log line. -/
private theorem log_net {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ x : ℝ, ∃ z : ℤ, ∃ j : ℕ, j ≤ J ∧
      z * Real.log 2 + j * Real.log 3 ≤ x ∧
      x ≤ z * Real.log 2 + j * Real.log 3 + ε := by
  obtain ⟨a, b, hd, hδε⟩ := small_step hε
  let δ : ℝ := a * Real.log 2 + b * Real.log 3
  have hd' : 0 < δ := hd
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := ⌊Real.log 2 / δ⌋₊
  let B : ℕ := K * b.natAbs
  refine ⟨2 * B, fun x ↦ ?_⟩
  let y := x - B * Real.log 3
  let h : ℤ := ⌊y / Real.log 2⌋
  let r : ℝ := y - h * Real.log 2
  have hr0 : 0 ≤ r :=
    sub_nonneg.mpr ((le_div_iff₀ h2).mp (Int.floor_le _))
  have hr2 : r < Real.log 2 := by
    have hf := (div_lt_iff₀ h2).mp (Int.lt_floor_add_one (y / Real.log 2))
    change y - h * Real.log 2 < Real.log 2
    change y < (h + 1 : ℝ) * Real.log 2 at hf
    linarith
  let i : ℕ := ⌊r / δ⌋₊
  have hi : i ≤ K := Nat.floor_mono (div_le_div_of_nonneg_right hr2.le hd'.le)
  have hi0 : (i : ℝ) * δ ≤ r :=
    (le_div_iff₀ hd').mp (Nat.floor_le (div_nonneg hr0 hd'.le))
  have hi1 : r < ((i : ℝ) + 1) * δ :=
    (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one (r / δ))
  have hab : |(i : ℤ) * b| ≤ B := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg i)]
    change _ ≤ ((K * b.natAbs : ℕ) : ℤ)
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hab
  let j := ((B : ℤ) + i * b).toNat
  have hj : (j : ℤ) = (B : ℤ) + i * b := Int.toNat_of_nonneg (by omega)
  have hjR : (j : ℝ) = (B : ℝ) + (i : ℝ) * (b : ℝ) := by exact_mod_cast hj
  refine ⟨h + i * a, j, by omega, ?_⟩
  have hsum : ((h + i * a : ℤ) : ℝ) * Real.log 2 + j * Real.log 3 = x - r + i * δ := by
    push_cast
    rw [hjR]
    dsimp [r, y, δ]
    ring
  rw [hsum]
  constructor
  · linarith
  · change δ < ε at hδε
    linarith

theorem smoothBrackets : SmoothBrackets := by
  intro ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have hε : 0 < Real.log ρ := Real.log_pos hρ
  obtain ⟨J, net⟩ := log_net hε
  refine ⟨J, fun T ↦ ?_⟩
  let L : ℝ := T * Real.log 2 + J * Real.log 3 + Real.log ρ
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp L)
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hnN⟩ := max_le_iff.mp hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbig : L ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr
    (hN.trans (by exact_mod_cast hnN))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  dsimp [L] at hbig
  constructor
  · obtain ⟨z, j, hj, hLo, hHi⟩ := net (Real.log n)
    have hj' : (j : ℝ) * Real.log 3 ≤ J * Real.log 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h3.le
    have hz : (T : ℤ) ≤ z := by
      have h : (T : ℝ) ≤ z := (le_of_mul_le_mul_right (by linarith : (T : ℝ) * Real.log 2 ≤ z * Real.log 2) h2)
      exact_mod_cast h
    have ht : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have ht' : (z.toNat : ℝ) = z := by exact_mod_cast ht
    refine ⟨z.toNat, j, by omega, hj, ?_, ?_⟩
    · have hr : (2 : ℝ)^z.toNat * 3^j ≤ n := by
        apply (Real.log_le_log_iff (by positivity) hn0).mp
        rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ht']
      exact_mod_cast hr
    · push_cast
      apply (Real.log_le_log_iff hn0 (by positivity)).mp
      rw [Real.log_mul hρ0.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, ht']
      linarith
  · obtain ⟨z, j, hj, hLo, hHi⟩ := net (-Real.log n)
    have hj0 : 0 ≤ (j : ℝ) * Real.log 3 := by positivity
    have hJ0 : 0 ≤ (J : ℝ) * Real.log 3 := by positivity
    have hz : (T : ℤ) ≤ -z := by
      have h : (T : ℝ) ≤ -(z : ℝ) := le_of_mul_le_mul_right
        (by linarith : (T : ℝ) * Real.log 2 ≤ -(z : ℝ) * Real.log 2) h2
      exact_mod_cast h
    have ht : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have ht' : ((-z).toNat : ℝ) = -(z : ℝ) := by exact_mod_cast ht
    refine ⟨(-z).toNat, j, by omega, hj, ?_, ?_⟩
    · have hr : (3 : ℝ)^j * n ≤ 2^(-z).toNat := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_mul (by positivity) hn0.ne', Real.log_pow, Real.log_pow, ht']
        linarith
      exact_mod_cast hr
    · push_cast
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul hρ0.ne' (by positivity), Real.log_mul (by positivity) hn0.ne',
        Real.log_pow, Real.log_pow, ht']
      linarith

end RamseyGrowth
