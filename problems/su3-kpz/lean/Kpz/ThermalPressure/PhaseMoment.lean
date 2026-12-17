import Kpz.ThermalPressure.PhaseEnergy

/-!
# A logarithmic estimate for the lift, uniformly on the reduced strip
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


namespace PhaseEnergy

attribute [local irreducible] stripPhase pathDerivative

omit [IsFiniteMeasure μ] in
lemma slope_nonneg (h : PhaseEnergy μ F T B) : 0 ≤ slope μ B := by
  have hb := log_nonneg h.large
  have hm : 0 ≤ μ.real univ := by positivity
  unfold slope
  positivity

lemma radial_inv (hT : 1/2 ≤ T) (ht : T < 1) (A : ℝ) :
    IntegrableOn (fun s : ℝ => A/(1-s*T)) (Ioc 0 1) ∧
      (∫ s in Ioc (0:ℝ) 1, A/(1-s*T)) = A * (-log (1-T)) / T := by
  have ht' : 0 < T := by linarith
  have he (s) (hs : s ∈ uIcc (0:ℝ) 1) : 1-s*T ≠ 0 := by
    rw [uIcc_of_le zero_le_one] at hs
    exact (sub_pos.mpr ((mul_le_of_le_one_left ht'.le hs.2).trans_lt ht)).ne'
  have hd (s) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => -A*log (1-x*T)/T) (A/(1-s*T)) s := by
    have hv := (((((hasDerivAt_id' s).mul_const T).const_sub 1).log (he s hs)).const_mul (-A))
    exact (hv.div_const T).congr_deriv (by have := he s hs; field_simp)
  have hi : IntervalIntegrable (fun s : ℝ => A/(1-s*T)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) he)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [mul_neg]

def momentCost (μ : Measure Ω) (T B : ℝ) :=
  μ.real univ * π + slope μ B * (-log (1-T)) / T

omit [IsFiniteMeasure μ] in
lemma cost_nonneg (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T) :
    0 ≤ momentCost μ T B := by
  have hp : 0 < T := by linarith
  have hn := neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr h.closed.le) (by linarith : 1-T ≤ 1))
  have hs := h.slope_nonneg
  unfold momentCost
  positivity

theorem moment (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T) (hz : |z.im| ≤ T/2) :
    Integrable (fun w => stripPhase (F w) z) μ ∧
    ∫ w, ‖stripPhase (F w) z‖ ∂μ ≤ momentCost μ T B * (1+|z.re|) := by
  let f := fun w => stripPhase (F w)
  let g := fun w (s : ℝ) => ‖pathDerivative (f w) ((s:ℂ)*z)‖
  have hm : Measurable (Function.uncurry f) := lift_measurable h.measurable
  have hg : Measurable (Function.uncurry g) := (measurable_path hm).norm.comp
    (measurable_fst.prodMk (measurable_snd.complex_ofReal.mul (measurable_const (a:=z))))
  have hc : z ∈ strip := by change |z.im| < 1/2; linarith [h.closed]
  have ha (w) := (h.phase w).lift
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hi : ∀ᵐ s ∂ν, Integrable (fun w => g w s) μ ∧
      ∫ w, g w s ∂μ ≤ slope μ B/(1-s*T) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
    have he (w) : g w s = ‖deriv (f w) ((s:ℂ)*z)‖ :=
      congrArg norm (pathDerivative_eq (ha w _ (radial_mem hc (Ioc_subset_Icc_self hs))).differentiableAt)
    simp only [he]
    exact h.derivative (mul_le_of_le_one_left (by linarith) hs.2) (by
      rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos hs.1,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hz hs.1.le)
  obtain ⟨ht,hv⟩ := radial_inv hT h.closed (slope μ B)
  obtain ⟨_,hi',hb⟩ := integral_bound_prod hg (fun _ _ => norm_nonneg _) hi ht
  have hh (w) := segment_ineq (ha w) hc (h.phase w).normalized
  have hn := (integrable_const (μ:=μ) π).add (hi'.const_mul ‖z‖)
  have hk : Integrable (fun w => f w z) μ :=
    hn.mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable (.of_forall hh)
  refine ⟨hk,(integral_mono hk.norm hn hh).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi'.const_mul _),integral_const_mul,
    integral_const,smul_eq_mul,momentCost,add_mul]
  have hh' : ‖z‖ ≤ 1+|z.re| :=
    (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [h.closed])
  refine add_le_add (le_mul_of_one_le_right (by positivity) (by simp)) ?_
  rw [mul_comm _ (1+|z.re|)]
  exact mul_le_mul hh' (hb.trans_eq hv) (integral_nonneg fun _ =>
    integral_nonneg fun _ => norm_nonneg _) (by positivity)

end PhaseEnergy

end Kpz.ThermalPressure
