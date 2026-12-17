import Kpz.ThermalPressure.StripAperture

/-!
# Pairing the reproduction identity with an unbounded phase lift
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Jet
variable {f g k w : ℝ → ℝ} {A : ℝ}

/-- The moment needed when the test function can grow linearly.
We use the absolute first moment even for signed functions. -/
def linearMass (g : ℝ → ℝ) := ∫ x, |g x| * (1+|x|)

lemma linearMass_nonneg (g : ℝ → ℝ) : 0 ≤ linearMass g := by
  apply integral_nonneg
  intro x
  positivity

structure LinearTest (w : ℝ → ℝ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  measurable : Measurable w
  growth : ∀ x, |w x| ≤ A*(1+|x|)

lemma LinearTest.shift (h : LinearTest w A) (x : ℝ) :
    LinearTest (fun y => w (y+x)) (A*(1+|x|)) := by
  have ha := h.nonneg
  refine ⟨by positivity,h.measurable.comp (measurable_id'.add_const x),fun y => ?_⟩
  refine (h.growth _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  nlinarith [abs_add_le y x,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

lemma linear_meas (hg : Integrable (fun x => g x * (1+|x|))) :
    AEStronglyMeasurable g volume := by
  have hf : AEStronglyMeasurable (fun x : ℝ => (1+|x|)⁻¹) volume := by fun_prop
  have hv := hg.aestronglyMeasurable.mul hf
  have he : (fun x => g x*(1+|x|)) * (fun x => ((1:ℝ)+|x|)⁻¹) = g := by
    funext x
    simp only [Pi.mul_apply,←div_eq_mul_inv,mul_div_cancel_right₀ _ (show (1:ℝ)+|x| ≠ 0 by positivity)]
  rwa [he] at hv

lemma LinearTest.integrable (h : LinearTest w A)
    (hg : Integrable (fun x => g x * (1+|x|))) :
    Integrable (fun x => g x * w x) := by
  apply Integrable.mono' (hg.abs.const_mul A)
  · exact (linear_meas hg).mul h.measurable.aestronglyMeasurable
  · refine .of_forall fun x => ?_
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 1+|x| by positivity)]
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (h.growth _) (abs_nonneg _)

lemma linear_mass_strip : Integrable (fun y => strip y * (1+|y|)) := by
  apply Integrable.mono' ((cauchy_kernel (show (0:ℝ) < 1 by norm_num)).1.const_mul 16)
  · exact (strip_measurable.mul (by fun_prop)).aestronglyMeasurable
  · refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (strip_pos _) (by positivity)),← mul_div_assoc,
      mul_one,le_div_iff₀ (by positivity)]
    calc
      _ = strip y * (1+|y|)^3 := by ring
      _ ≤ strip y * (1+|y|)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by simp) (by decide)) (strip_pos _).le
      _ ≤ _ := strip_fourth y

lemma linear_kernel (hg : Integrable (fun x => g x * (1+|x|))) :
    Integrable (fun r : ℝ × ℝ => |g r.1 * (1+|r.1|)| * (strip (r.1-r.2) * (1+|r.1-r.2|)))
      (volume.prod volume) := by
  let p := fun y => strip y * (1+|y|)
  have hp : Measurable p := strip_measurable.mul (by fun_prop)
  have hm : AEStronglyMeasurable (fun r : ℝ × ℝ => |g r.1 * (1+|r.1|)| * p (r.1-r.2))
      (volume.prod volume) := hg.abs.aestronglyMeasurable.comp_fst.mul
    (hp.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  constructor
  · exact .of_forall fun x => ((integrable_comp_sub_left p x).mpr linear_mass_strip).const_mul |g x*(1+|x|)|
  · simp only [norm_mul,Real.norm_eq_abs,abs_abs,integral_const_mul]
    have he (x : ℝ) : (∫ y, |p (x-y)|) = ∫ y, |p y| := integral_sub_left_eq_self (fun y => |p y|) volume x
    simp_rw [he]
    exact hg.abs.mul_const _

lemma LinearTest.pairing (h : LinearTest w A)
    (hg : Integrable (fun x => g x * (1+|x|))) :
    (∫ x, g x * Jet.extend w x) = ∫ y, Jet.extend g y * w y := by
  have hi : Integrable (Function.uncurry (fun x y => g x * strip (x-y) * w y))
      (volume.prod volume) := by
    have hm := linear_meas hg
    apply Integrable.mono' ((linear_kernel hg).const_mul A)
    · exact (hm.comp_fst.mul
        (strip_measurable.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        (h.measurable.comp measurable_snd).aestronglyMeasurable
    · refine .of_forall fun ⟨x,y⟩ => ?_
      have hh := (h.shift x).growth (y-x)
      rw [sub_add_cancel,abs_sub_comm] at hh
      simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_mul,
        abs_of_pos (strip_pos _),abs_of_pos (show 0 < 1+|x| by positivity)]
      exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (abs_nonneg _) (strip_pos _).le)).trans_eq
        (by ring)
  have he := integral_integral_swap hi
  simp_rw [integral_mul_const] at he
  conv_rhs at he =>
    enter [2,y,1,2,x]
    rw [strip_symm,mul_comm]
  simp_rw [mul_assoc,integral_const_mul] at he
  exact he

lemma Reproduces.linear (h : Reproduces f g k) (hw : LinearTest w A)
    (hf : Integrable (fun x => f x * (1+|x|)))
    (hg : Integrable (fun x => g x * (1+|x|)))
    (hk : Integrable (fun x => k x * (1+|x|))) :
    (∫ x, f x * w x) = (∫ y, g y * Jet.extend w y) + ∫ x, k x * w x := by
  rw [hw.pairing hg,←sub_eq_iff_eq_add,←integral_sub (hw.integrable hf) (hw.integrable hk)]
  simp_rw [h.formula,add_mul,add_sub_cancel_right]

end Kpz.ThermalPressure
