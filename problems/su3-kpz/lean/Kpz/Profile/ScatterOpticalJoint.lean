import Kpz.Profile.ScatterOpticalCurrent
import Kpz.Profile.WaveFrequencyLaw

/-!
# The current law at nonzero rescaled momentum

For nonzero rescaled momentum we dilate the limiting frequency
probability and multiply by the Ward factor. The same transform
describes this measure and the optical density at momentum zero.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {P : ProbabilityMeasure ℝ}

def joint (G : ℝ → ℝ) (P : ProbabilityMeasure ℝ) (κ : ℝ) : Measure ℝ :=
  if κ = 0 then limitMeasure G else
    ((P : Measure ℝ).map (|κ|^(3/2:ℝ) * ·)).withDensity
      (fun y : ℝ => ENNReal.ofReal (y^2 / κ^2))

@[simp] lemma joint_zero (G : ℝ → ℝ) (P : ProbabilityMeasure ℝ) :
    joint G P 0 = limitMeasure G := by simp [joint]

lemma symmetric_joint (hp : FrequencyLaw G P) (κ : ℝ) :
    (joint G P κ).map (fun x => -x) = joint G P κ := by
  unfold joint
  split
  · exact symmetric_limit _
  apply symmetric_density _ (by fun_prop) (fun x => by rw [neg_sq])
  apply symmetric_of_charFun
  intro t
  rw [charFun_map_mul,charFun_map_mul,mul_neg,symmetric_charFun hp.symmetric]

lemma symmetric_current_zone (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {k : ℝ} (hk : |k| ≤ Real.pi) : (Ik q k).map (fun x => -x) = Ik q k := by
  by_cases he : k = 0
  · rw [he]; exact symmetric_current_zero hH h0 ht
  apply symmetric_current_of_dispersion hH h0 ht
  exact lt_of_lt_of_le (by have := abs_pos.mpr he; positivity) (Dk_ge_abs_jordan hk)

private lemma kernel_weight (t κ y : ℝ) :
    y^2 / κ^2 * kernT t y = 2 / κ^2 * (1 - Real.cos (y*t)) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [kernT,ite_eq_right hy]
  field_simp

private lemma joint_weight (κ t : ℝ) (μ : ProbabilityMeasure ℝ) :
    let ν := (μ : Measure ℝ).withDensity (fun y => ENNReal.ofReal (y^2 / κ^2))
    Integrable (kernT t) ν ∧
    (∫ x, kernT t x ∂ν) = 2/κ^2*(1-(charFun (μ : Measure ℝ) t).re) := by
  intro ν
  have hd : Measurable (fun y : ℝ => ENNReal.ofReal (y^2 / κ^2)) := by fun_prop
  have hpos (y : ℝ) : 0 ≤ y^2/κ^2 := by positivity
  have hi : Integrable (fun y => 1-Real.cos (y*t)) (μ : Measure ℝ) :=
    (integrable_const _).sub (integrable_cos _)
  unfold ν
  rw [integrable_withDensity_iff_integrable_smul' hd (by simp),
    integral_withDensity_eq_integral_toReal_smul hd (by simp)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hpos _),kernel_weight]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (integrable_const _) (integrable_cos _),
    integral_cos_eq_re_charFun]
  simp

private lemma freq_scaling (hg : Function.Even G) {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    2/κ^2*(1-frequencyResponse G (|κ|^(3/2:ℝ)*t)) =
      2*|t|^(4/3:ℝ)*G (κ*|t|^(2/3:ℝ)) := by
  have hp : |κ|^(3/2:ℝ) ≥ 0 := by positivity
  have he : G (|κ| * |t|^(2/3:ℝ)) = G (κ*|t|^(2/3:ℝ)) := by
    rcases abs_cases κ with ⟨hk,_⟩|⟨hk,_⟩
    · rw [hk]
    rw [hk,neg_mul,hg]
  rw [frequencyResponse,response,abs_mul,abs_of_nonneg hp,
    Real.mul_rpow hp (abs_nonneg t),← Real.rpow_mul (abs_nonneg κ),
    show (3/2:ℝ)*(2/3) = 1 by norm_num,Real.rpow_one,he,mul_pow,sq_abs,
    ← Real.rpow_mul_natCast (abs_nonneg t),show (2/3:ℝ)*((2:ℕ):ℝ) = 4/3 by norm_num]
  field_simp
  ring

theorem joint_kernel (hp : FrequencyLaw G P) (hg : Function.Even G)
    (h0 : 0 < G 0) (κ t : ℝ) :
    Integrable (kernT t) (joint G P κ) ∧
      (∫ x, kernT t x ∂joint G P κ) = 2*|t|^(4/3:ℝ)*G (κ*|t|^(2/3:ℝ)) := by
  by_cases hκ : κ = 0
  · rw [hκ,joint_zero,zero_mul,mul_right_comm _ _ (G 0)]
    exact limit_kernel h0 t
  rw [joint,ite_eq_right hκ]
  have hw := joint_weight κ t (P.map (|κ|^(3/2:ℝ) * ·))
  simp only [ProbabilityMeasure.toMeasure_map,charFun_map_mul,hp _,Complex.ofReal_re] at hw
  exact ⟨hw.1,hw.2.trans (freq_scaling hg hκ t)⟩

end Kpz.Profile.Optical
