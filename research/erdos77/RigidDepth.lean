import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Basic

namespace Erdos77

/-- A depth labeling distinguishes same-depth vertices by their incident
colors at some strictly shallower vertex. -/
def depthDistinguishes {V C : Type*} (depth : V → ℕ) (color : V → V → C) : Prop :=
  ∀ ⦃u v⦄, u ≠ v → depth u = depth v →
    ∃ w, depth w < depth u ∧ color u w ≠ color v w

/-- A depth- and color-preserving map fixes each vertex. The witness for a
purported displacement is already fixed by strong induction on depth. -/
theorem eq_id_of_depthDistinguishes {V C : Type*}
    {depth : V → ℕ} {color : V → V → C}
    (hdistinguishes : depthDistinguishes depth color)
    (f : V → V) (hdepth : ∀ v, depth (f v) = depth v)
    (hcolor : ∀ u v, color (f u) (f v) = color u v) :
    f = id := by
  have hfixed : ∀ n (v : V), depth v = n → f v = v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_contra hne
      obtain ⟨w, hw, hdiff⟩ := hdistinguishes hne (hdepth v)
      have hlt : depth w < n := by
        rwa [hdepth v, hv] at hw
      have hfw : f w = w := ih (depth w) hlt w rfl
      exact hdiff (by simpa only [hfw] using hcolor v w)
  funext v
  exact hfixed (depth v) v rfl

/-- A distinguishing depth labeling on the target allows at most one
label- and color-preserving isomorphism from a labeled source. -/
theorem eq_of_depthPreservingEquivs {V W C : Type*}
    {depthV : V → ℕ} {depthW : W → ℕ}
    {colorV : V → V → C} {colorW : W → W → C}
    (hdistinguishes : depthDistinguishes depthW colorW)
    (f g : V ≃ W)
    (hdepthF : ∀ v, depthW (f v) = depthV v)
    (hdepthG : ∀ v, depthW (g v) = depthV v)
    (hcolorF : ∀ u v, colorW (f u) (f v) = colorV u v)
    (hcolorG : ∀ u v, colorW (g u) (g v) = colorV u v) :
    f = g := by
  have hdepth (w : W) : depthW (g (f.symm w)) = depthW w := by
    rw [hdepthG, ← hdepthF, f.apply_symm_apply]
  have hcolor (u v : W) :
      colorW (g (f.symm u)) (g (f.symm v)) = colorW u v := by
    rw [hcolorG, ← hcolorF, f.apply_symm_apply, f.apply_symm_apply]
  have h := eq_id_of_depthDistinguishes hdistinguishes
    (fun w => g (f.symm w)) hdepth hcolor
  ext v
  simpa only [id, f.symm_apply_apply] using (congrFun h (f v)).symm

#print axioms eq_id_of_depthDistinguishes
#print axioms eq_of_depthPreservingEquivs

end Erdos77
