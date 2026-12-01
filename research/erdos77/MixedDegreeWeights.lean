import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Finite weighted mixed codegrees and their quadratic expansion. -/

namespace Erdos77.MixedDegreeWeights

open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- Finite expectation with vertex masses w. -/
def avg (w g : V → ℝ) : ℝ := ∑ x, w x * g x

/-- The weighted red adjacency operator. -/
def redOp (w : V → ℝ) (red : V → V → ℝ) (g : V → ℝ) (x : V) : ℝ :=
  avg w (fun z => red x z * g z)

/-- The weighted red degree. -/
def degree (w : V → ℝ) (red : V → V → ℝ) (x : V) : ℝ :=
  avg w (red x)

/-- The mixed codegree with the first edge red and the second edge blue. -/
def mixed (w : V → ℝ) (red : V → V → ℝ) (x y : V) : ℝ :=
  avg w (fun z => red x z * (1 - red y z))

/-- Average mixed codegree under the complementary vertex multipliers 1+f and 1-f. -/
def mixedAverage (w : V → ℝ) (red : V → V → ℝ) (f : V → ℝ) : ℝ :=
  avg w (fun x => avg w (fun y => (1 + f x) * (1 - f y) * mixed w red x y))

private theorem avg_add (w g h : V → ℝ) :
    avg w (fun x => g x + h x) = avg w g + avg w h := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

private theorem avg_sub (w g h : V → ℝ) :
    avg w (fun x => g x - h x) = avg w g - avg w h := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

private theorem avg_const (w : V → ℝ) (mass : ∑ x, w x = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by
  simp only [avg, ← Finset.sum_mul, mass, one_mul]

private theorem avg_mul_const (w g : V → ℝ) (c : ℝ) :
    avg w (fun x => g x * c) = avg w g * c := by
  simp only [avg, ← mul_assoc, Finset.sum_mul]

private theorem avg_const_mul (w g : V → ℝ) (c : ℝ) :
    avg w (fun x => c * g x) = c * avg w g := by
  calc
    avg w (fun x => c * g x) = avg w (fun x => g x * c) := by
      apply congrArg (avg w)
      funext x
      exact mul_comm c (g x)
    _ = avg w g * c := avg_mul_const w g c
    _ = c * avg w g := mul_comm _ _

private theorem avg_swap (w : V → ℝ) (g : V → V → ℝ) :
    avg w (fun x => avg w (g x)) = avg w (fun y => avg w (fun x => g x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Factor the two endpoint averages by fixing their common neighbor first. -/
theorem mixedAverage_factor (w : V → ℝ) (red : V → V → ℝ) (f : V → ℝ)
    (mass : ∑ x, w x = 1) (symm : ∀ x y, red x y = red y x)
    (center : avg w f = 0) :
    mixedAverage w red f =
      avg w (fun z => (degree w red z + redOp w red f z) *
        (1 - degree w red z + redOp w red f z)) := by
  let A : V → V → ℝ := fun x z => red x z * (1 + f x)
  let B : V → V → ℝ := fun y z => (1 - red y z) * (1 - f y)
  have expand :
      mixedAverage w red f =
        avg w (fun z =>
          avg w (fun x => red z x * (1 + f x)) *
            avg w (fun y => (1 - red z y) * (1 - f y))) := by
    calc
      mixedAverage w red f =
          avg w (fun x => avg w (fun y => avg w (fun z => A x z * B y z))) := by
        unfold mixedAverage mixed
        apply congrArg (avg w)
        funext x
        apply congrArg (avg w)
        funext y
        rw [← avg_const_mul]
        apply congrArg (avg w)
        funext z
        dsimp [A, B]
        ring
      _ = avg w (fun x => avg w (fun z => avg w (fun y => A x z * B y z))) := by
        apply congrArg (avg w)
        funext x
        exact avg_swap w (fun y z => A x z * B y z)
      _ = avg w (fun z => avg w (fun x => avg w (fun y => A x z * B y z))) :=
        avg_swap w (fun x z => avg w (fun y => A x z * B y z))
      _ = _ := by
        apply congrArg (avg w)
        funext z
        simp only [avg_const_mul, avg_mul_const, A, B, symm _ z]
  rw [expand]
  apply congrArg (avg w)
  funext z
  have redFactor :
      avg w (fun x => red z x * (1 + f x)) = degree w red z + redOp w red f z := by
    simp only [mul_add, mul_one, avg_add, degree, redOp]
  have blueFactor :
      avg w (fun y => (1 - red z y) * (1 - f y)) =
        1 - degree w red z + redOp w red f z := by
    have eqn : (fun y => (1 - red z y) * (1 - f y)) =
        fun y => ((1 - red z y) - f y) + red z y * f y := by
      funext y
      ring
    rw [eqn, avg_add, avg_sub, avg_sub, avg_const w mass, center, sub_zero]
    rfl
  rw [redFactor, blueFactor]

/-- The mixed-codegree expectation equals the degree term, the centered degree
correlation, and the squared norm of the weighted red operator. -/
theorem mixedAverage_eq (w : V → ℝ) (red : V → V → ℝ) (f : V → ℝ)
    (mass : ∑ x, w x = 1) (symm : ∀ x y, red x y = red y x)
    (center : avg w f = 0) :
    let d := degree w red
    let P := avg w d
    let Hf := redOp w red f
    mixedAverage w red f =
      P * (1 - P) - avg w (fun x => (d x - P)^2) +
      avg w (fun x => f x * (d x - P)) + avg w (fun x => (Hf x)^2) := by
  let d := degree w red
  let P := avg w d
  let Hf := redOp w red f
  change mixedAverage w red f =
    P * (1 - P) - avg w (fun x => (d x - P)^2) +
    avg w (fun x => f x * (d x - P)) + avg w (fun x => (Hf x)^2)
  have operatorMean : avg w Hf = avg w (fun x => f x * (d x - P)) := by
    calc
      avg w Hf = avg w (fun y => avg w (fun x => red x y * f y)) :=
        avg_swap w (fun x y => red x y * f y)
      _ = avg w (fun y => d y * f y) := by
        apply congrArg (avg w)
        funext y
        simp only [symm _ y, avg_mul_const, d, degree]
      _ = avg w (fun y => f y * (d y - P)) := by
        simp only [mul_sub, avg_sub, avg_mul_const, center, zero_mul, sub_zero, mul_comm]
  have degreeTerm : avg w (fun x => d x * (1 - d x)) =
      P * (1 - P) - avg w (fun x => (d x - P)^2) := by
    have hl : (fun x => d x * (1 - d x)) = fun x => d x - (d x)^2 := by
      funext x
      ring
    have hr : (fun x => (d x - P)^2) =
        fun x => ((d x)^2 - (2 * P) * d x) + P^2 := by
      funext x
      ring
    rw [hl, hr, avg_sub, avg_add, avg_sub, avg_const _ mass, avg_const_mul]
    change P - avg w (fun x => (d x)^2) =
      P * (1 - P) - (avg w (fun x => (d x)^2) - 2 * P * P + P^2)
    ring
  calc
    mixedAverage w red f = avg w (fun x => (d x + Hf x) * (1 - d x + Hf x)) :=
      mixedAverage_factor w red f mass symm center
    _ = avg w (fun x => (d x * (1 - d x) + Hf x) + (Hf x)^2) := by
      apply congrArg (avg w)
      funext x
      ring
    _ = _ := by rw [avg_add, avg_add, degreeTerm, operatorMean]

end Erdos77.MixedDegreeWeights
