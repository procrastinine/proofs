import Kpz.ThermalState.FusionFractions

/-!
# First differences of rational tails
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def translate (t : ℕ) (v : ℂ) (f : ScalarField) : ScalarField :=
  fun n z => f (n+t) (z+v)

lemma translate_factor (t : ℕ) (v : ℂ) (e : Bool) (w : ℂ) :
    translate t v (reciprocal e w) =
      reciprocal e (v + (if e then tip else -tip)*t + w) := by
  funext n z
  rw [translate,reciprocal,reciprocal,lineFactor_move,add_assoc]

namespace Fraction

variable {k : ℕ} {f : ScalarField}

lemma shift (hf : Fraction k f) (t : ℕ) (v : ℂ) :
    Fraction k (translate t v f) := by
  induction hf with
  | zero k => exact zero _
  | const c => exact const _
  | inv e w => rw [translate_factor]; exact inv _ _
  | add _ _ hi hj => exact hi.add hj
  | mul _ _ hi hj => exact hi.mul hj
  | congr _ he hi => exact hi.congr (he.move _ _)

lemma inv_diff (e : Bool) (v w : ℂ) :
    Fraction 2 (reciprocal e v - reciprocal e w) := by
  refine (((inv e v).mul (inv e w)).smul (w-v)).congr ?_
  refine ((factor_bound e v).and (factor_bound e w)).mono fun n z ⟨hv,hw⟩ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,reciprocal]
  field_simp [hv.1,hw.1]
  ring

lemma diff (hf : Fraction k f) (t : ℕ) (v : ℂ) :
    Fraction (k+1) (translate t v f - f) := by
  induction hf with
  | zero k =>
    rw [show translate t v 0 = 0 from rfl,sub_self]
    exact zero _
  | const c =>
    rw [show translate t v (fun _ _ => c) = (fun _ _ => c) from rfl,sub_self]
    exact zero _
  | inv e w => rw [translate_factor]; exact inv_diff _ _ _
  | add _ _ hi hj =>
    exact (hi.add hj).congr (Large.of_forall fun n z => by simp [translate];ring)
  | @mul k l f g hf hg hi hj =>
    have hr := hf.mul hj
    rw [←Nat.add_assoc] at hr
    have hs := hi.mul (hg.shift t v)
    rw [Nat.succ_add] at hs
    exact (hs.add hr).congr (Large.of_forall fun n z => by simp [translate];ring)
  | congr _ he hi =>
    exact hi.congr (((he.move t v).and he).mono fun _ _ ⟨hx,hy⟩ => congrArg₂ (·-·) hx hy)

end Fraction

end Kpz.ThermalState.Fusion
