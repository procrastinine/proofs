module

public import Kpz.Profile.WaveMomentumPacket
public import Kpz.Profile.WaveUniformFixed

/-!
# The squared difference under a change of momentum density

Multiplying a squared phase difference by a spatial character gives
three terms. They are determined by the original spatial distribution
and the two orientations of the time correlation. Uniqueness of the
Fourier transform applies to the resulting positive finite measures.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter
open scoped ENNReal ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Clock

def loss (u : ℝ) (z : ℂ) : ℝ := 2 - 2*(phase (-u)*z).re

private lemma phase_mul (u v : ℝ) : phase u * phase v = phase (u+v) := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

private lemma phase_conj (u : ℝ) : conj (phase u) = phase (-u) := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,neg_mul,mul_neg]

lemma loss_phase (u v : ℝ) : loss u (phase v) = ‖phase u - phase v‖^2 := by
  rw [loss,phase_mul,chord,show -u+v = -(u-v) by ring]
  simp only [phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

lemma loss_real (u v : ℝ) : loss u (v:ℂ) = 2 - 2*(cos u * v) := by
  simp only [loss,phase,mul_comm Complex.I,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re,Real.cos_neg]

private lemma loss_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) (u : ℝ) : 0 ≤ loss u z ∧ loss u z ≤ 4 := by
  have h := Complex.abs_re_le_norm (phase (-u) * z)
  rw [norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul] at h
  have ht := abs_le.mp (h.trans hz)
  unfold loss phase
  constructor <;> linarith only [ht.1,ht.2]

private lemma loss_test (s x p : ℝ) (z : ℂ) :
    (loss (x*p) z : ℂ) * phase (s*p) =
      2*phase (s*p) - phase ((s-x)*p)*z - conj (phase ((-s-x)*p)*z) := by
  rw [loss,Complex.ofReal_sub,← Complex.add_conj,Complex.ofReal_ofNat,
    map_mul,phase_conj,map_mul,phase_conj,
    show (s-x)*p = s*p + -(x*p) by ring,
    show -((-s-x)*p) = s*p + -(-(x*p)) by ring,← phase_mul,← phase_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Packet Ω} {Z : Ω → ℂ}

namespace Packet

private def errorMeasure (P : Packet Ω) (Z : Ω → ℂ) (x : ℝ) :=
  ((P.law : Measure Ω).withDensity
    (fun y => ENNReal.ofReal (loss (x*P.p 0 y) (Z y)))).map (P.p 0)

private lemma error_finite (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1) (x : ℝ) :
    IsFiniteMeasure (P.errorMeasure Z x) := by
  have hp := P.momentum 0
  have hi : Integrable (fun y => loss (x*P.p 0 y) (Z y)) (P.law : Measure Ω) := by
    refine (integrable_const (4:ℝ)).mono' (by unfold loss phase; fun_prop) ?_
    refine .of_forall fun y => ?_
    have hy := loss_bounds (hb y) (x*P.p 0 y)
    rw [Real.norm_of_nonneg hy.1]
    exact hy.2
  have hn : 0 ≤ᵐ[(P.law : Measure Ω)] (fun y => loss (x*P.p 0 y) (Z y)) :=
    .of_forall fun y => (loss_bounds (hb y) _).1
  have := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal hi hn).symm.trans_ne ENNReal.ofReal_ne_top)
  unfold errorMeasure
  infer_instance

private lemma error_characteristic (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1) (x s : ℝ) :
    charFun (P.errorMeasure Z x) s =
      (∫ y, 2*phase (s*P.p 0 y) ∂(P.law : Measure Ω)) -
      (∫ y, phase ((s-x)*P.p 0 y)*Z y ∂(P.law : Measure Ω)) -
      conj (∫ y, phase ((-s-x)*P.p 0 y)*Z y ∂(P.law : Measure Ω)) := by
  have hp := P.momentum 0
  have hd : Measurable (fun y => ENNReal.ofReal (loss (x*P.p 0 y) (Z y))) := by
    unfold loss phase
    fun_prop
  have hi (u : ℝ) : Integrable (fun y => phase (u*P.p 0 y)) (P.law : Measure Ω) :=
    (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop)
      (.of_forall fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  have hj (u : ℝ) : Integrable (fun y => phase (u*P.p 0 y)*Z y) (P.law : Measure Ω) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (.of_forall fun y => ?_)
    rw [norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact hb y
  have hk : Integrable (fun y => conj (phase ((-s-x)*P.p 0 y)*Z y)) (P.law : Measure Ω) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (.of_forall fun y => ?_)
    rw [Complex.norm_conj,norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact hb y
  have hl : Integrable (fun y => 2*phase (s*P.p 0 y) - phase ((s-x)*P.p 0 y)*Z y)
      (P.law : Measure Ω) := ((hi s).const_mul _).sub (hj _)
  rw [charFun_apply_real,errorMeasure,integral_map hp.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul hd (by simp),← integral_conj,
    ← integral_sub ((hi s).const_mul (2:ℂ)) (hj (s-x)),← integral_sub hl hk]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (loss_bounds (hb y) _).1,Complex.real_smul]
  rw [← loss_test,phase,mul_comm Complex.I,Complex.ofReal_mul]

private lemma error_integral (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1) (x : ℝ) :
    (∫ k, (cutWeight k).toReal ∂P.errorMeasure Z x) =
      ∫ y, loss (x*P.p 0 y) (Z y) ∂P.toCut.ν := by
  have hp := P.momentum 0
  have hd : Measurable (fun y => ENNReal.ofReal (loss (x*P.p 0 y) (Z y))) := by
    unfold loss phase
    fun_prop
  have hc : Measurable (fun y => cutWeight (P.p 0 y)) := cutWeight_measurable.comp hp
  dsimp only [toCut]
  rw [errorMeasure,integral_map hp.aemeasurable cutWeight_measurable.ennreal_toReal.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (by simp),
    integral_withDensity_eq_integral_toReal_smul hc
      (by simp [cutWeight])]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (loss_bounds (hb y) _).1,smul_eq_mul,smul_eq_mul,mul_comm]

private lemma integrable_error (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1) (x : ℝ) :
    Integrable (fun k => (cutWeight k).toReal) (P.errorMeasure Z x) ↔
      Integrable (fun y => loss (x*P.p 0 y) (Z y)) P.toCut.ν := by
  have hp := P.momentum 0
  have hd : Measurable (fun y => ENNReal.ofReal (loss (x*P.p 0 y) (Z y))) := by
    unfold loss phase
    fun_prop
  have hc : Measurable (fun y => cutWeight (P.p 0 y)) := cutWeight_measurable.comp hp
  dsimp only [toCut]
  rw [errorMeasure,integrable_map_measure cutWeight_measurable.ennreal_toReal.aestronglyMeasurable
    hp.aemeasurable,integrable_withDensity_iff_integrable_smul' hd (by simp),
    integrable_withDensity_iff_integrable_smul' hc (by simp [cutWeight])]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (loss_bounds (hb _) _).1,smul_eq_mul,
    mul_comm]

private lemma error_measure_eq {Y : Ω → ℂ} (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1)
    (hn : Measurable Y) (hc : ∀ y, ‖Y y‖ ≤ 1)
    (h : ∀ s, (∫ y, phase (s*P.p 0 y)*Z y ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y)*Y y ∂(P.law : Measure Ω)) (x : ℝ) :
    P.errorMeasure Z x = P.errorMeasure Y x := by
  have := error_finite (P := P) hm hb x
  have := error_finite (P := P) hn hc x
  apply Measure.ext_of_charFun
  funext s
  rw [error_characteristic hm hb,error_characteristic hn hc,h,h]

theorem error_integrable {Y : Ω → ℂ} (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1)
    (hn : Measurable Y) (hc : ∀ y, ‖Y y‖ ≤ 1)
    (h : ∀ s, (∫ y, phase (s*P.p 0 y)*Z y ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y)*Y y ∂(P.law : Measure Ω)) (x : ℝ) :
    Integrable (fun y => loss (x*P.p 0 y) (Z y)) P.toCut.ν ↔
      Integrable (fun y => loss (x*P.p 0 y) (Y y)) P.toCut.ν := by
  rw [← integrable_error hm hb,← integrable_error hn hc,error_measure_eq hm hb hn hc h]

theorem error_eq {Y : Ω → ℂ} (hm : Measurable Z) (hb : ∀ y, ‖Z y‖ ≤ 1)
    (hn : Measurable Y) (hc : ∀ y, ‖Y y‖ ≤ 1)
    (h : ∀ s, (∫ y, phase (s*P.p 0 y)*Z y ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y)*Y y ∂(P.law : Measure Ω)) (x : ℝ) :
    (∫ y, loss (x*P.p 0 y) (Z y) ∂P.toCut.ν) =
      ∫ y, loss (x*P.p 0 y) (Y y) ∂P.toCut.ν := by
  rw [← error_integral hm hb,← error_integral hn hc,error_measure_eq hm hb hn hc h]

end Packet

end Kpz.Profile.UniformColour.Certificate.Clock
