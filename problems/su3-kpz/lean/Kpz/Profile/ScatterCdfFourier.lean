import Kpz.Profile.WaveStepMass

/-!
# The second derivative of a cosine primitive

An integrable Fourier response determines an even bounded continuous
function by inversion. We use the same primitive for the rescaled
frequency distribution and for the spatial covariance. Its first
derivative contains a bounded sinc factor and its second derivative
recovers twice the inverse cosine transform.
-/

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Kpz.Profile.Cosine
open Kpz.Transport

variable {F : ℝ → ℝ} {x t : ℝ}

def integrand (F : ℝ → ℝ) (x t : ℝ) := (1-F t*cos (t*x))*weight 1 t

def primitive (F : ℝ → ℝ) (x : ℝ) := (∫ t in Ioi (0:ℝ), integrand F x t)/momentNormalizer 1

def slope (F : ℝ → ℝ) (x : ℝ) :=
  (∫ t in Ioi (0:ℝ), F t*(sin (t*x)/t))/momentNormalizer 1

def density (F : ℝ → ℝ) (x : ℝ) := (∫ t in Ioi (0:ℝ), F t*cos (t*x))/π

def bound (F : ℝ → ℝ) := (∫ t in Ioi (0:ℝ), |F t|)/π

lemma bound_nonneg (F : ℝ → ℝ) : 0 ≤ bound F := by
  unfold bound
  positivity

lemma density_even (F : ℝ → ℝ) : Function.Even (density F) := by
  intro x
  simp only [density,mul_neg,cos_neg]

lemma density_bound (hF : IntegrableOn F (Ioi 0)) (x : ℝ) : |density F x| ≤ bound F := by
  rw [density,bound,abs_div,abs_of_pos Real.pi_pos,←Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hF.abs ?_) pi_pos.le
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

lemma density_continuous (hF : IntegrableOn F (Ioi 0)) : Continuous (density F) := by
  refine (continuous_of_dominated (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun x t => F t*cos (t*x)) (fun x => hF.aestronglyMeasurable.mul (by fun_prop))
    (fun x => ae_of_all _ fun t => ?_) hF.abs (ae_of_all _ fun t => by fun_prop)).div_const _
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

private lemma sine_bound (F : ℝ → ℝ) (x : ℝ) (ht : 0 < t) :
    ‖F t*(sin (t*x)/t)‖ ≤ |x| * |F t| := by
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos ht,mul_comm |x|]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right abs_sin_le_abs ht.le).trans_eq ?_)
    (abs_nonneg _)
  rw [abs_mul,abs_of_pos ht,mul_div_cancel_left₀ _ ht.ne']

private lemma integrand_derivative (F : ℝ → ℝ) (x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun y => integrand F y t) (F t*(sin (t*x)/t)) x := by
  have h := (((((hasDerivAt_id' x).const_mul t).cos).const_mul (F t)).const_sub 1).mul_const
    (weight 1 t)
  refine h.congr_deriv ?_
  rw [weight,abs_of_pos ht,show (-1-1:ℝ) = -2 by norm_num,Real.rpow_neg ht.le,Real.rpow_two]
  field_simp

theorem primitive_derivative (hc : Continuous F) (hF : IntegrableOn F (Ioi 0))
    (hi : IntegrableOn (integrand F x) (Ioi 0)) :
    HasDerivAt (primitive F) (slope F x) x := by
  have hfm := hc.measurable
  have hm : Metric.ball x 1 ∈ 𝓝 x := Metric.ball_mem_nhds x zero_lt_one
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0:ℝ))) (F := integrand F)
    (F' := fun y t => F t*(sin (t*y)/t)) hm
    (Eventually.of_forall fun y => by apply Measurable.aestronglyMeasurable;unfold integrand weight;fun_prop) hi
    (by apply Measurable.aestronglyMeasurable;fun_prop) (bound := fun t => (|x|+1)*|F t|) ?_ (hF.abs.const_mul _) ?_
  · exact h.2.div_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have he : |y| ≤ |x|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hy
      exact (abs_sub_le_iff.mp (le_of_lt hy)).elim (fun _ _ => by
        rw [abs_le];constructor <;> linarith [le_abs_self x,neg_le_abs x])
    exact (sine_bound F y ht).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact fun y _ => integrand_derivative F y ht

theorem slope_derivative (hc : Continuous F) (hF : IntegrableOn F (Ioi 0)) (x : ℝ) :
    HasDerivAt (slope F) (2*density F x) x := by
  have hfm := hc.measurable
  have hi : IntegrableOn (fun t => F t*(sin (t*x)/t)) (Ioi 0) := by
    apply (hF.abs.const_mul |x|).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using sine_bound F x ht
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0:ℝ))) (x₀ := x) (s := univ)
    (F := fun y t => F t*(sin (t*y)/t)) (F' := fun y t => F t*cos (t*y)) univ_mem
    (Eventually.of_forall fun y => by apply Measurable.aestronglyMeasurable;fun_prop) hi (by fun_prop) ?_ hF.abs ?_
  · refine (h.2.div_const (momentNormalizer 1)).congr_deriv ?_
    rw [Step.momentNormalizer_one,density]
    ring
  · refine ae_of_all _ fun t y _ => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro y _
  have ht' : 0 < t := ht
  refine ((((hasDerivAt_id' y).const_mul t).sin.div_const t).const_mul (F t)).congr_deriv ?_
  field_simp

end Kpz.Profile.Cosine
