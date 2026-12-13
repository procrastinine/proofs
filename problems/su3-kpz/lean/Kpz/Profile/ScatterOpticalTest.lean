import Kpz.Profile.ScatterOpticalAverage

/-!
# Comparing current measures against continuous tests

Three estimates suffice on a compact interval. Its mass is controlled
by one value of the transform, the test has a modulus of continuity,
and the two transforms differ by at most a quadratic error. The bound
below is uniform in the two measures.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Transport Kpz.ZeroMomentum

variable {μ ν : Measure ℝ} {r b R F B D : ℝ} {f : ℝ → ℝ}

lemma compact_data (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ R F : ℝ, 1 ≤ R ∧ 0 < F ∧ (∀ y, R-1 < |y| → f y = 0) ∧ (∀ y, |f y| ≤ F) := by
  have hc : IsCompact (tsupport f) := hk
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|A|+1,|C|+1,by simp,by positivity,fun y hy => ?_,fun y => ?_⟩
  · by_contra he
    have hs : y ∈ tsupport f := subset_closure (s := Function.support f) he
    have hl : |y| ≤ A := hA y hs
    linarith [le_abs_self A]
  by_cases he : f y = 0
  · rw [he,abs_zero]; positivity
  have hs : y ∈ tsupport f := subset_closure (s := Function.support f) he
  have hl : |f y| ≤ C := hC y hs
  linarith [le_abs_self C]

lemma compact_uniform (hf : Continuous f) (hs : ∀ y, R-1 < |y| → f y = 0) :
    UniformContinuous f := by
  have he := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-R) R) hf.continuousOn
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp he ε hε
  refine ⟨min δ 1,by positivity,fun x y hxy => ?_⟩
  rw [Real.dist_eq,lt_min_iff] at hxy
  by_cases hx : |x| ≤ R
  · by_cases hy : |y| ≤ R
    · exact hd x (abs_le.mp hx) y (abs_le.mp hy) (by rw [Real.dist_eq]; exact hxy.1)
    rw [hs y (by linarith),hs x (by linarith [abs_sub_abs_le_abs_sub y x,abs_sub_comm x y]),
      dist_self]
    exact hε
  rw [hs x (by linarith),hs y (by linarith [abs_sub_abs_le_abs_sub x y]),dist_self]
  exact hε

lemma local_integrable (hf : Continuous f) (hs : ∀ y, R-1 < |y| → f y = 0)
    (hF : ∀ x, |f x| ≤ F) (hm : μ (Icc (-R) R) < ∞) : Integrable f μ := by
  have h : IntegrableOn f (Icc (-R) R) μ :=
    (integrableOn_const (C := F) hm.ne).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hF x)
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => hs x ?_
  rw [mem_Icc,←abs_le] at hx
  linarith

private lemma average_error (hf : Continuous f) (hi : Integrable f)
    (hs : ∀ y, R-1 < |y| → f y = 0) (hF : ∀ x, |f x| ≤ F)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hh : 0 ≤ F) (hb : 0 ≤ b)
    (hm : ∀ x y, |x-y| ≤ r → |f y-f x| ≤ b)
    (hμ : μ (Icc (-R) R) < ∞) (hu : μ.real (Icc (-R) R) ≤ 2*R^2*B)
    (ht : Integrable (kernT r) μ) :
    |(∫ x, tentAverage r f x ∂tilt μ r) - r^4*∫ x, f x ∂μ| ≤
      2*R^2*B*(r^4*(b+r^2*R^2*F)) := by
  have := tilt_finite ht
  have ht' := (tent_fubini (tilt μ r) hi hr).1
  rw [tilt, integrable_withDensity_iff_integrable_smul'
    (measurable_kernT r).ennreal_ofReal (by simp)] at ht'
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (kernT_nonneg _ _)] at ht'
  rw [tilt_integral,←integral_const_mul,←integral_sub ht'
    ((local_integrable hf hs hF hμ).const_mul _),←Real.norm_eq_abs]
  have hj : Integrable ((Icc (-R) R).indicator (fun _ => r^4*(b+r^2*R^2*F))) μ :=
    (integrableOn_const hμ.ne).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_of_norm_le hj (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact pointwise_error hi hs hF hr hr' hm x
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

private lemma average_comparison [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : Integrable f) (hr : 0 ≤ r)
    (he : ∀ z, |(∫ x, tent r (x-z) ∂μ) - ∫ x, tent r (x-z) ∂ν| ≤ D) :
    |(∫ x, tentAverage r f x ∂μ) - ∫ x, tentAverage r f x ∂ν| ≤ (∫ y, |f y|)*D := by
  obtain ⟨_,hμ,heμ⟩ := tent_fubini μ hi hr
  obtain ⟨_,hν,heν⟩ := tent_fubini ν hi hr
  rw [heμ,heν,←integral_sub hμ hν, ←Real.norm_eq_abs,←integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const _) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (he y) (abs_nonneg _)

theorem compare (hf : Continuous f) (hi : Integrable f)
    (hR : 1 ≤ R) (hs : ∀ y, R-1 < |y| → f y = 0) (hF : ∀ x, |f x| ≤ F)
    (hr : 0 < r) (hr' : r ≤ 1) (hh : 0 ≤ F) (hb : 0 ≤ b)
    (hm : ∀ x y, |x-y| ≤ r → |f y-f x| ≤ b)
    (hμ : μ.map (fun x => -x) = μ) (hν : ν.map (fun x => -x) = ν)
    (hiμ : ∀ t, Integrable (kernT t) μ) (hiν : ∀ t, Integrable (kernT t) ν)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbμ : ∀ t, |t| ≤ 1 → (∫ x, kernT t x ∂μ) ≤ B)
    (hbν : ∀ t, |t| ≤ 1 → (∫ x, kernT t x ∂ν) ≤ B)
    (he : ∀ t, |(∫ x, kernT t x ∂μ) - ∫ x, kernT t x ∂ν| ≤ D*r^20*(1+t^2)) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      4*R^2*B*(b+r^2*R^2*F) + (∫ y, |f y|)*tentConstant*(2*B+3*D)*r := by
  have hR' : 0 < R := by linarith
  have hR1 : |R⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hR
  have har : |r| ≤ 1 := by rwa [abs_of_pos hr]
  obtain ⟨hmμ,hMμ⟩ := measure_bound hR' (hiμ _) (hbμ _ hR1)
  obtain ⟨hmν,hMν⟩ := measure_bound hR' (hiν _) (hbν _ hR1)
  have haμ := average_error hf hi hs hF hr.le hr' hh hb hm hmμ hMμ (hiμ _)
  have haν := average_error hf hi hs hF hr.le hr' hh hb hm hmν hMν (hiν _)
  have hcomp := shifted_tilt_bound hμ hν hiμ hiν har hr.le (by linarith)
    (pow_pos hr 5) (pow_le_one₀ hr.le hr') hB hD (hbμ _ har) (hbν _ har)
    (fun t => by rw [←pow_mul,show (5:ℕ)*4 = 20 by rfl]; exact he t)
  have := tilt_finite (hiμ r)
  have := tilt_finite (hiν r)
  have htest := average_comparison hi hr.le hcomp
  apply le_of_mul_le_mul_left _ (pow_pos hr 4)
  rw [←abs_of_pos (pow_pos hr 4),←abs_mul,abs_of_pos (pow_pos hr 4),mul_sub]
  rw [abs_le] at haμ haν htest ⊢
  constructor <;> linarith

end Kpz.Profile.Optical
