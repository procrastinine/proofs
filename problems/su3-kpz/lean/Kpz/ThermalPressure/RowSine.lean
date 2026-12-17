import Kpz.ThermalPressure.RowObservable

/-!
# Testing a frequency against bounded sine functions
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}



namespace SineTest
variable {f : Ω → ℝ} {δ r : ℝ}

def probe (hf : Measurable f) (t : ℝ) : Jet.Test Ω where
  z w := sin (t*f w)
  measurable := (measurable_const.mul hf).sin
  bound _ := abs_sin_le_one _

def deficit (μ : Measure Ω) (f : Ω → ℝ) (t : ℝ) :=
  ∫ w, 1 - cos (t*f w) ∂μ

lemma integrable (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Measurable f) (t : ℝ) :
    Integrable (fun w => 1 - cos (t*f w)) μ := by
  refine (integrable_const (2:ℝ)).mono'
    (measurable_const.sub (measurable_const.mul hf).cos).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith [neg_one_le_cos (t*f w)]

lemma derivative (hf : Measurable f) (hi : Integrable f μ) (t : ℝ) :
    HasDerivAt (deficit μ f) (∫ w, (probe hf t).z w * f w ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x w => 1 - cos (x*f w)) (F':=fun x w => (probe hf x).z w*f w)
    (x₀:=t) (s:=Set.univ) univ_mem
    (.of_forall fun x => (integrable μ hf x).aestronglyMeasurable)
    (integrable μ hf t) (((probe hf t).measurable.mul hf).aestronglyMeasurable)
    (.of_forall fun w x _ => ?_) hi.abs (.of_forall fun w x _ => ?_)).2
  · rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((probe hf x).bound _)
  · refine ((((hasDerivAt_id' x).mul_const (f w)).cos).const_sub 1).congr_deriv ?_
    simp [probe]

lemma control (hf : Measurable f) (hi : Integrable f μ)
    (hh : ∀ t ∈ Icc (0:ℝ) T, |∫ w, (probe hf t).z w * f w ∂μ| ≤ B)
    (ht : t ∈ Icc (0:ℝ) T) : deficit μ f t ≤ B*t := by
  have ha (x : ℝ) (_ : x ∈ Icc 0 T) :=
    (derivative hf hi x).hasDerivWithinAt (s:=Icc 0 T)
  have hb (x : ℝ) (hx : x ∈ Ico 0 T) : ‖∫ w, (probe hf x).z w * f w ∂μ‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hh x ⟨hx.1,hx.2.le⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' ha hb t ht
  rw [show deficit μ f 0 = 0 by simp [deficit],sub_zero,sub_zero,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

def piece (r x : ℝ) := min |x| (x^2/r)

lemma small (hr : 0 < r) (x : ℝ) : |x| ≤ r + piece r x := by
  by_cases hv : |x| ≤ r
  · exact hv.trans (le_add_of_nonneg_right (le_min (abs_nonneg _) (by positivity)))
  have hh : |x| ≤ x^2/r := by
    rw [le_div_iff₀ hr,←sq_abs,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hv) (abs_nonneg x)
  rw [piece,min_eq_left hh]
  exact le_add_of_nonneg_left hr.le

lemma step (hr : 0 < r) (x : ℝ) :
    piece r x ≤ piece (r*2) x + (π^2/4*r)*(1-cos (r⁻¹*x)) := by
  have hp : 0 ≤ (π^2/4*r)*(1-cos (r⁻¹*x)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))
  unfold piece
  rw [←sub_le_iff_le_add]
  apply le_min
  · exact (sub_le_self _ hp).trans (min_le_left _ _)
  rw [sub_le_iff_le_add]
  rcases le_total (r*2) |x| with h|h
  · refine (min_le_left _ _).trans (le_add_of_le_of_nonneg ?_ hp)
    rw [le_div_iff₀ (by positivity),←sq_abs,sq]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hh : |r⁻¹*x| ≤ π := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < r⁻¹),inv_mul_le_iff₀ hr]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) hr.le)
  have hc := Real.cos_le_one_sub_mul_cos_sq hh
  refine (min_le_right _ _).trans ?_
  field_simp at hc ⊢
  linarith

end SineTest

end Kpz.ThermalPressure
