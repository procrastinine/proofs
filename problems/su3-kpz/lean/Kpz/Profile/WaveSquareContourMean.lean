import Kpz.Profile.WaveSegmentCircle
import Kpz.Profile.WaveSquareWeightedMean

/-!
# Contour estimate for random edge variations

Rotate the Cauchy kernel before applying its logarithmic integral estimate.
The contour may depend on deterministic labels, while the boundary values
on it can have arbitrary correlations.
-/

noncomputable section

open Real MeasureTheory Filter Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square.Contour

variable {L R : ℝ} {c : ℂ}

private lemma prefactors (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hc : ‖c‖ ≤ Real.exp (thickness L)) :
    ‖1+c‖ ≤ 3 ∧ ‖c‖/R ≤ Real.exp (-(1/(110*L))) := by
  have hp : 0 < R := (Real.exp_pos _).trans_le hr
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have ha : 0 ≤ thickness L := by
    have h := Real.log_pos hl
    have h' := zero_lt_one.trans hl
    unfold thickness
    positivity
  let z : ℂ := π - thickness L * Complex.I
  have hz : |z.im| ≤ thickness L := by simp [z,abs_of_nonneg ha]
  have he : Variation.boundary 0 z = (Real.exp (thickness L) : ℂ) := by
    rw [Variation.boundary,ite_eq_left rfl,spectral]
    have hh : Complex.I * (↑(1:ℝ):ℂ) * z = π * Complex.I + (thickness L : ℂ) := by
      simp only [z,Complex.ofReal_one,mul_one,mul_sub]
      rw [← mul_assoc,mul_comm Complex.I (↑(thickness L)),mul_assoc,Complex.I_mul_I]
      ring
    rw [hh,Complex.exp_add,Complex.exp_pi_mul_I,Complex.ofReal_exp]
    ring
  have h := Variation.boundary_bounds hL hz 0 hr
  rw [he,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1 + Real.exp (thickness L)),
    abs_of_pos (Real.exp_pos _)] at h
  refine ⟨(norm_add_le _ _).trans ?_, (div_le_div_of_nonneg_right hc hp.le).trans h.2⟩
  rw [norm_one]
  linarith only [h.1,hc]

private def point (c : ℂ) (R t : ℝ) := circleMap 0 R (t + Complex.arg c)
private def weight (c : ℂ) (R t : ℝ) :=
  ((2*(π:ℂ))⁻¹ * ((1+c)*kernel c (point c R t)))

private lemma norm_point (c : ℂ) (hR : 0 < R) (t : ℝ) : ‖point c R t‖ = R := by
  simp [point,abs_of_pos hR]

private lemma norm_weight (hR : 0 < R) (t : ℝ) :
    ‖weight c R t‖ = (2*π)⁻¹ * ‖1+c‖ * factor (‖c‖/R) t := by
  have h₁ : point c R t - c = R * (Complex.exp (Complex.I * t) - ↑(‖c‖/R)) *
      Complex.exp (Complex.arg c * Complex.I) := by
    rw [point,circleMap,zero_add,Complex.ofReal_add,add_mul,Complex.exp_add,
      Complex.ofReal_div, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne'),
      sub_mul,Complex.norm_mul_exp_arg_mul_I]
    rw [mul_comm Complex.I (↑t), mul_assoc]
  rw [weight,norm_mul,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pi_pos,kernel,norm_div,norm_point _ hR,h₁,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    Complex.norm_exp_ofReal_mul_I,mul_one,factor]
  rw [div_mul_eq_div_div,div_self hR.ne',one_div,mul_assoc]

private lemma integral_weight (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hc : ‖c‖ ≤ Real.exp (thickness L)) :
    Continuous (weight c R) ∧
    (∫ t in Ioc (-π) π, ‖weight c R t‖) ≤ 6*Real.log L := by
  have hp : 0 < R := (Real.exp_pos _).trans_le hr
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  have hh := Real.log_pos hl
  obtain ⟨h₁,h₂⟩ := prefactors hL hr hc
  have hcr : ‖c‖ < R := by
    have h₃ : Real.exp (-(1/(110*L))) < 1 := Real.exp_lt_one_iff.mpr (by
      exact neg_neg_of_pos (by positivity))
    simpa only [one_mul] using (div_lt_iff₀ hp).mp (h₂.trans_lt h₃)
  constructor
  · have hpc : Continuous (point c R) :=
      (continuous_circleMap _ _).comp (continuous_id.add continuous_const)
    have hkc := (kernel_continuous hcr).comp_continuous hpc
      (fun t => mem_sphere_zero_iff_norm.mpr (norm_point c hp t))
    exact continuous_const.mul (continuous_const.mul hkc)
  simp_rw [norm_weight hp]
  rw [integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mass hL (by positivity) h₂) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2*π)⁻¹)) (by positivity))
  field_simp
  linarith

private lemma shifted (f : ℂ → ℂ) :
    circleAverage (fun z => (1+c)*kernel c z * f z) 0 R =
      ∫ t in Ioc (-π) π, weight c R t * f (point c R t) := by
  rw [circleAverage_eq_integral_add (Complex.arg c - π)]
  let g t := (1+c)*kernel c (point c R t) * f (point c R t)
  have he : ∀ t : ℝ, t + (Complex.arg c - π) = t + (-π) + Complex.arg c := by
    intro t
    ring
  simp_rw [he]
  change (2*π)⁻¹ • (∫ t in (0:ℝ)..2*π, g (t + -π)) = _
  rw [intervalIntegral.integral_comp_add_right g,zero_add,
    show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [g,weight,mul_assoc]

theorem averaged {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℝ} (hL : 10^27 ≤ L) (hr : Real.exp (1/(100*L)) ≤ R)
    (hc : ‖c‖ ≤ Real.exp (thickness L)) (_hs : 0 ≤ S)
    (F : Ω → ℂ → ℂ) (hm : Measurable (Function.uncurry F))
    (hi : ∀ z, ‖z‖ = R → Integrable (fun p => ‖F p z‖^2) μ)
    (he : ∀ z, ‖z‖ = R → (∫ p, ‖F p z‖^2 ∂μ) ≤ S^2) :
    let t := fun p => ‖circleAverage (fun z => (1+c)*kernel c z * F p z) 0 R‖^2
    Integrable t μ ∧ (∫ p, t p ∂μ) ≤ (6*Real.log L*S)^2 := by
  have hp : 0 < R := (Real.exp_pos _).trans_le hr
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hpc : Continuous (point c R) :=
    (continuous_circleMap _ _).comp (continuous_id.add continuous_const)
  obtain ⟨hw,hb⟩ := integral_weight hL hr hc
  have hiw : IntegrableOn (weight c R) (Icc (-π) π) := hw.continuousOn.integrableOn_Icc
  dsimp only
  simp_rw [shifted]
  exact weighted_mean hw.measurable (hiw.mono_set Ioc_subset_Icc_self)
    (mul_pos (by norm_num) (Real.log_pos hl)) hb (fun p t => F p (point c R t))
    (hm.comp (measurable_fst.prodMk (hpc.measurable.comp measurable_snd)))
    (fun t => hi _ (norm_point c hp t)) (fun t => he _ (norm_point c hp t))

end Kpz.Profile.UniformColour.Certificate.Square.Contour
