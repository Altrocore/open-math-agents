import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite red-clique bounds for deleting low-weight vertices and cloning
high-weight vertices in a Ramsey coloring. -/

open scoped BigOperators Classical

namespace Erdos77.ThresholdClone

variable {V : Type*} {G : SimpleGraph V}

/-- A retained clique containing a high vertex has fewer than `t` vertices,
provided that every red `t`-clique has nonpositive total weight. -/
theorem small_of_high {t : ℕ} (ht : 0 < t) (w : V → ℝ) (z : ℝ)
    (nonpos : ∀ A : Finset V, G.IsNClique t A → (∑ x ∈ A, w x) ≤ 0)
    {C : Finset V} (hC : G.IsClique (C : Set V))
    (retained : ∀ x ∈ C, -z ≤ w x)
    {v : V} (hv : v ∈ C) (high : ((t - 1 : ℕ) : ℝ) * z < w v) :
    C.card < t := by
  classical
  by_contra! hcard
  have enough : t - 1 ≤ (C.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨B, hB, cardB⟩ := Finset.exists_subset_card_eq enough
  have hvB : v ∉ B := fun h => Finset.notMem_erase v _ (hB h)
  have subset : insert v B ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hv
    · exact Finset.erase_subset v C (hB h)
  have top : G.IsNClique t (insert v B) := by
    refine ⟨SimpleGraph.IsClique.subset ?_ hC, ?_⟩
    · exact subset
    · rw [Finset.card_insert_of_notMem hvB, cardB]
      omega
  have lower : (∑ _x ∈ B, -z) ≤ ∑ x ∈ B, w x :=
    Finset.sum_le_sum fun _ hx => retained _ (Finset.erase_subset v C (hB hx))
  rw [Finset.sum_const, cardB, nsmul_eq_mul, mul_neg] at lower
  have bound := nonpos _ top
  rw [Finset.sum_insert hvB] at bound
  linarith

/-- In a clique of surviving vertices, replacing each high vertex by `q`
red clones preserves the red cap. Low vertices have already been removed. -/
theorem cap_of_threshold_clones {r t q : ℕ} (ht : 0 < t)
    (hq : 1 ≤ q) (hqt : q * (t - 1) ≤ r)
    (w : V → ℝ) (z : ℝ)
    (nonpos : ∀ A : Finset V, G.IsNClique t A → (∑ x ∈ A, w x) ≤ 0)
    {C : Finset V} (hC : G.IsClique (C : Set V)) (hcap : C.card ≤ r)
    (retained : ∀ x ∈ C, -z ≤ w x) :
    (∑ x ∈ C, if ((t - 1 : ℕ) : ℝ) * z < w x then q else 1) ≤ r := by
  classical
  by_cases hasHigh : ∃ v ∈ C, ((t - 1 : ℕ) : ℝ) * z < w v
  · obtain ⟨v, hv, high⟩ := hasHigh
    have small := small_of_high ht w z nonpos hC retained hv high
    calc
      (∑ x ∈ C, if ((t - 1 : ℕ) : ℝ) * z < w x then q else 1) ≤
          ∑ _x ∈ C, q := Finset.sum_le_sum fun x _ => by split <;> omega
      _ = C.card * q := by simp
      _ ≤ q * (t - 1) := by
        rw [Nat.mul_comm q (t - 1)]
        exact Nat.mul_le_mul_right q (by omega)
      _ ≤ r := hqt
  · calc
      (∑ x ∈ C, if ((t - 1 : ℕ) : ℝ) * z < w x then q else 1) =
          ∑ _x ∈ C, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        exact if_neg fun h => hasHigh ⟨x, hx, h⟩
      _ ≤ r := by simpa using hcap

/-- The integer multiplicities satisfy the red clique constraints on the
original coloring, with multiplicity zero at deleted vertices. -/
theorem weighted_clique_cap {r t q : ℕ} (ht : 0 < t)
    (hq : 1 ≤ q) (hqt : q * (t - 1) ≤ r)
    (w : V → ℝ) (z : ℝ)
    (nonpos : ∀ A : Finset V, G.IsNClique t A → (∑ x ∈ A, w x) ≤ 0)
    {C : Finset V} (hC : G.IsClique (C : Set V)) (hcap : C.card ≤ r) :
    (∑ x ∈ C, if -z ≤ w x then
      (if ((t - 1 : ℕ) : ℝ) * z < w x then q else 1) else 0) ≤ r := by
  classical
  rw [← Finset.sum_filter]
  let D := C.filter fun x => -z ≤ w x
  have sub : D ⊆ C := Finset.filter_subset _ _
  exact cap_of_threshold_clones ht hq hqt w z nonpos
    (SimpleGraph.IsClique.subset sub hC)
    ((Finset.card_le_card sub).trans hcap)
    (fun x hx => (Finset.mem_filter.mp hx).2)

open MeasureTheory

private noncomputable def layer (a : ℝ) : ℝ → ℝ :=
  (Set.Ioo 0 a).indicator (1 : ℝ → ℝ)

private theorem layer_integrable (a : ℝ) : Integrable (layer a) := by
  rw [layer, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by simp [Real.volume_Ioo])

private theorem integral_layer (a : ℝ) : (∫ z, layer a z) = max a 0 := by
  rw [layer, integral_indicator_one measurableSet_Ioo, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal']

private theorem sum_layer_eq_count [Fintype V] (a : V → ℝ) {z : ℝ} (hz : 0 < z) :
    (∑ x, layer (a x) z) = ((Finset.univ.filter fun x => z < a x).card : ℝ) := by
  classical
  simp only [layer, Set.indicator_apply, Set.mem_Ioo, hz, true_and]
  rw [← Finset.sum_filter]
  simp

/-- Integrate the finite count inequality, using intervals of length `max (a x) 0`. -/
theorem layer_count_bound [Fintype V] (a b : V → ℝ) (c : ℝ)
    (bounds : ∀ z : ℝ, 0 < z →
        c * ((Finset.univ.filter fun x => z < a x).card : ℝ) ≤
          ((Finset.univ.filter fun x => z < b x).card : ℝ)) :
    c * (∑ x, max (a x) 0) ≤ ∑ x, max (b x) 0 := by
  classical
  have ha : Integrable (fun z => ∑ x, layer (a x) z) :=
    integrable_finsetSum _ (fun x _ => layer_integrable (a x))
  have hb : Integrable (fun z => ∑ x, layer (b x) z) :=
    integrable_finsetSum _ (fun x _ => layer_integrable (b x))
  have intBound := integral_mono (ha.const_mul c) hb (fun z => by
    by_cases hz : 0 < z
    · rw [sum_layer_eq_count a hz, sum_layer_eq_count b hz]
      exact bounds z hz
    · simp [layer, hz])
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => layer_integrable (a x)),
    integral_finsetSum _ (fun x _ => layer_integrable (b x))] at intBound
  simpa only [integral_layer] using intBound

/-- No feasible integer block replacement increases the number of vertices. -/
def NoProfitableBlowup [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ m : V → ℕ, (∀ C : Finset V, G.IsClique (C : Set V) → (∑ x ∈ C, m x) ≤ r) →
    (∑ x, m x) ≤ Fintype.card V

/-- Integrating maximality over thresholds rules out a positive-total vertex
weight whose total is nonpositive on every red `t`-clique. -/
theorem sum_nonpos_of_cliques [Fintype V] {r t : ℕ} (ht : 2 ≤ t)
    (hrt : t * (t - 1) ≤ r) (cap : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ r)
    (maximal : NoProfitableBlowup G r) (w : V → ℝ)
    (nonpos : ∀ A : Finset V, G.IsNClique t A → (∑ x ∈ A, w x) ≤ 0) :
    (∑ x, w x) ≤ 0 := by
  classical
  let d : ℝ := ((t - 1 : ℕ) : ℝ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < t - 1 by omega)
  have hcast : ((t : ℝ) - 1) = d := by dsimp [d]; rw [Nat.cast_sub (by omega)]; norm_num
  have counts (z : ℝ) (hz : 0 < z) :
      d * ((Finset.univ.filter fun x => z < w x / d).card : ℝ) ≤
        ((Finset.univ.filter fun x => z < -w x).card : ℝ) := by
    let m (x : V) : ℕ := if -z ≤ w x then (if d * z < w x then t else 1) else 0
    have hmax := maximal m (fun C hC =>
      weighted_clique_cap (by omega) (by omega) hrt w z nonpos hC (cap C hC))
    have hreal : (∑ x, (m x : ℝ)) ≤ Fintype.card V := by exact_mod_cast hmax
    have point (x : V) :
        (m x : ℝ) + (if z < -w x then 1 else 0) =
          1 + (if z < w x / d then d else 0) := by
      by_cases hhigh : d * z < w x
      · have hp : 0 ≤ w x := (mul_nonneg hd.le hz.le).trans hhigh.le
        have hkeep : -z ≤ w x := by linarith
        have hn : ¬ z < -w x := by linarith
        have hdiv : z < w x / d := (lt_div_iff₀ hd).2 (by simpa [mul_comm] using hhigh)
        simp [m, hkeep, hhigh, hn, hdiv] ; linarith
      · have hdiv : ¬ z < w x / d := fun h => hhigh (by simpa [mul_comm] using (lt_div_iff₀ hd).1 h)
        by_cases hlow : z < -w x
        · have hkeep : ¬ -z ≤ w x := by linarith
          simp [m, hkeep, hlow, hdiv]
        · have hkeep : -z ≤ w x := by linarith
          simp [m, hkeep, hhigh, hlow, hdiv]
    have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => point x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at eq
    rw [← Finset.sum_filter, ← Finset.sum_filter] at eq
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at eq
    rw [mul_comm d]
    linarith
  have intBound := layer_count_bound (fun x => w x / d) (fun x => -w x) d counts
  have scale (x : V) : d * max (w x / d) 0 = max (w x) 0 := by
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
    congr 1
    field_simp
  rw [Finset.mul_sum] at intBound
  simp only [scale] at intBound
  have decomp (x : V) : w x = max (w x) 0 - max (-w x) 0 := by
    by_cases hx : 0 ≤ w x
    · rw [max_eq_left hx, max_eq_right (by linarith : -w x ≤ 0), sub_zero]
    · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith : 0 ≤ -w x)]
      ring
  calc
    (∑ x, w x) = (∑ x, max (w x) 0) - ∑ x, max (-w x) 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => decomp x
    _ ≤ 0 := sub_nonpos.mpr intBound

/-- The incidence vector of a clique, with coordinates zero or one. -/
noncomputable def incidence (C : Finset V) (v : V) : ℝ := by
  classical
  exact if v ∈ C then 1 else 0

private theorem functional_incidence [Fintype V] (f : (V → ℝ) →L[ℝ] ℝ) (x : V → ℝ) :
    f x = ∑ v, f (Pi.single v 1) * x v := by
  classical
  calc
    f x = f (∑ v, Pi.single v (x v)) := by rw [LinearMap.sum_single_apply]
    _ = ∑ v, f (Pi.single v (x v)) := map_sum f _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have h : Pi.single v (x v) = x v • (Pi.single v 1 : V → ℝ) := by
        ext u
        by_cases hu : u = v <;> simp [hu]
      rw [h, map_smul]
      exact mul_comm _ _

/-- A maximum-order integer block replacement condition, at red capacity at
least `t(t-1)`, forces the uniform vertex vector into the red clique hull. -/
theorem uniform_mem_convexHull [Fintype V] [Nonempty V] {r t : ℕ} (ht : 2 ≤ t)
    (hrt : t * (t - 1) ≤ r) (cap : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ r)
    (maximal : NoProfitableBlowup G r) :
    (fun _ : V => (t : ℝ) / Fintype.card V) ∈
      convexHull ℝ (incidence '' {C : Finset V | G.IsNClique t C}) := by
  classical
  let K := incidence '' {C : Finset V | G.IsNClique t C}
  let U : V → ℝ := fun _ => (t : ℝ) / Fintype.card V
  change U ∈ convexHull ℝ K
  by_contra h
  have disj : Disjoint (convexHull ℝ K) {U} := Set.disjoint_singleton_right.mpr h
  have finite : K.Finite := Set.toFinite _
  obtain ⟨f, a, b, left, ab, right⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ _) (finite.isCompact_convexHull ℝ)
    (convex_singleton U) isClosed_singleton disj
  have fu : a < f U := ab.trans (right U (Set.mem_singleton U))
  let w (v : V) : ℝ := f (Pi.single v 1) - a / t
  have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have all (C : Finset V) (top : G.IsNClique t C) : (∑ v ∈ C, w v) ≤ 0 := by
    have fc := left (incidence C) (subset_convexHull ℝ _ ⟨C, top, rfl⟩)
    rw [functional_incidence] at fc
    simp only [incidence, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at fc
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at fc
    dsimp [w]
    rw [Finset.sum_sub_distrib, Finset.sum_const, top.card_eq, nsmul_eq_mul]
    have eq : (t : ℝ) * (a / t) = a := by field_simp
    linarith
  have bound := sum_nonpos_of_cliques ht hrt cap maximal w all
  dsimp only [w] at bound
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  rw [functional_incidence] at fu
  simp only [U, ← Finset.sum_mul] at fu
  have factor := (div_pos ht' hn').le
  have eq : ((Fintype.card V : ℝ) * (a / t)) * (t / Fintype.card V) = a := by field_simp
  have prod := mul_le_mul_of_nonneg_right (sub_nonpos.mp bound) factor
  linarith

#print axioms small_of_high
#print axioms cap_of_threshold_clones
#print axioms weighted_clique_cap
#print axioms layer_count_bound
#print axioms sum_nonpos_of_cliques
#print axioms uniform_mem_convexHull

end Erdos77.ThresholdClone
