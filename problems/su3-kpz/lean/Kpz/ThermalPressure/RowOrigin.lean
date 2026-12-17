import Kpz.ThermalPressure.RowKernel
import Kpz.Profile.JetChord

/-!
# The contact term of the normalized real lift
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


namespace RowSum

variable {M : ℝ} {C : Cutoff} {i j : RowIndex d}

open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {a b c : Ω → ℂ} {L K : ℝ}

open PhaseEnergy Finset
variable {F : RowIndex d → Ω → ℂ → ℂ} {R D T B : ℝ}

attribute [local irreducible] stripPhase

lemma origin {f : ℂ → ℂ} (hf : PhasePath f) :
    |(stripPhase f 0).re - (f 0).im| ≤ (π^3/24)*‖1-f 0‖^2 := by
  let x := (stripPhase f 0).re
  have hx : |x| ≤ π := (Complex.abs_re_le_norm _).trans hf.normalized
  have he : f 0 = Angle.unit x := by
    have h₀ := hf.real 0
    rw [Complex.ofReal_zero] at h₀
    have hr : (x:ℂ) = stripPhase f 0 := by
      apply Complex.ext <;> simp [x,h₀]
    rw [← hf.exponential 0 (by simp),Angle.unit,hr,mul_comm]
  rw [he,Angle.unit_im,norm_sub_rev,Jet.chord_one_sq]
  refine (Real.abs_sub_sin_le x).trans ?_
  have ht : |x|^3 ≤ π*x^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hc := Real.cos_le_one_sub_mul_cos_sq hx
  have hs := mul_le_mul_of_nonneg_left hc (sq_nonneg π)
  field_simp at hs
  nlinarith [mul_le_mul_of_nonneg_left hs pi_pos.le]

lemma Window.origin (hw : Window μ F M R D T B) (Z : Jet.Test Ω)
    (hi : i ∈ rowSupport d M) :
    |axisError μ Z (F i) 0| ≤ (π^3/24)*D^2*width i^4 := by
  let q := fun w => stripPhase (F i w) 0
  let p := fun w => F i w 0
  have h := hw.regular i
  have ha : Integrable (fun w => (Z.z w:ℂ)*q w) μ :=
    (h.lift.tested Z).integrable (by simp)
  have hb : Integrable (fun w => (Z.z w:ℂ)*p w) μ :=
    (h.mean.tested Z).integrable (by simp)
  have hs := hw.amplitude hi 0
  simp only [atReal,Complex.ofReal_zero,abs_zero,add_zero] at hs
  simp only [axisError,Pi.sub_apply,realLift,testedLift,axisSignal,averageLift,Complex.ofReal_zero]
  have he := congrArg₂ ((· - ·) : ℝ → ℝ → ℝ) (integral_re ha).symm (integral_im hb).symm
  refine (congrArg abs he).trans_le ?_
  rw [←integral_sub ha.re hb.im,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hs.integrable.const_mul (π^3/24))
    (Filter.Eventually.of_forall fun w => ?_)).trans ?_
  · change ‖((Z.z w:ℂ)*q w).re - ((Z.z w:ℂ)*p w).im‖ ≤ _
    rw [Real.norm_eq_abs,Complex.re_ofReal_mul,Complex.im_ofReal_mul,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound _)).trans (RowSum.origin (h.path w))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hs.budget (by positivity)).trans_eq (by ring)

end RowSum

end Kpz.ThermalPressure
