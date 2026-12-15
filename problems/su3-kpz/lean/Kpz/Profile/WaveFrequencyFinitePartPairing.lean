import Kpz.Profile.WaveFrequencyFinitePartScaling
import Kpz.Transport.MomentsKernel
import Kpz.Setting.CharFun

/-!
# Subtracting the homogeneous frequency law

The singular density is integrated against a cosine difference before
the order of integration is switched. The full-line mass is twice the
positive half-line normalization used for fractional spatial moments.
-/

noncomputable section

open Real MeasureTheory Filter Set SchwartzMap

namespace Kpz.Profile.Frequency.FinitePart

open Kpz.Transport Kpz.Setting

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {A r : ℝ}
  {g H : 𝓢(ℝ,ℝ)}

theorem kernel (t : ℝ) :
    Integrable (fun u : ℝ => (1-cos (u*t)) * |u|^(-7/3:ℝ)) ∧
    (∫ u : ℝ, (1-cos (u*t)) * |u|^(-7/3:ℝ)) =
      |t|^(4/3:ℝ) * (2 * momentNormalizer (4/3)) := by
  let f := fun u : ℝ => (1-cos (u*t)) * |u|^(-7/3:ℝ)
  obtain ⟨hi,he⟩ := fractionalKernel_dilate (by norm_num : (0:ℝ) < 4/3) (by norm_num) t
  simp only [weight,show (-1-4/3:ℝ) = -7/3 by norm_num] at hi he
  have hn (u : ℝ) : f (-u) = f u := by simp [f,neg_mul]
  have hs : IntegrableOn f (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    change IntegrableOn f (Ioi 0) at hi
    simpa only [hn,neg_Ioi,neg_zero] using hi.comp_neg
  have ha (u : ℝ) : f |u| = f u := by
    rcases abs_cases u with ⟨h,_⟩|⟨h,_⟩
    · rw [h]
    · rw [h,hn]
  constructor
  · simpa using hs.union hi
  · have h := integral_comp_abs (f := f)
    simp only [ha] at h
    rw [h,he]
    ring

theorem weighted_moment (g : 𝓢(ℝ,ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ξ => g ξ * |2*π*ξ| ^ p) := by
  apply (integrable_moment g hp).mono' (by fun_prop)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_mul (g ξ),abs_of_nonneg (Real.rpow_nonneg _ _)]
  exact abs_nonneg _

theorem tail_pairing (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ)))) :
    Integrable (fun u => H u * |u|^(-7/3:ℝ)) ∧
      (∫ u, H u * |u|^(-7/3:ℝ)) =
        (∫ ξ, g ξ * |2*π*ξ|^(4/3:ℝ)) * (2 * momentNormalizer (4/3)) :=
  kernel_pairing (Q := fun t => 1 - cos t) (by fun_prop)
    (fun t => sub_nonneg.mpr (cos_le_one t)) (by norm_num) kernel hg

private theorem probability_pairing (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ))))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (fun ω => H (r*ω)) μ ∧
    Integrable (fun ξ => g ξ * (1-(charFun μ (r*(2*π*ξ))).re)) ∧
    (∫ ω, H (r*ω) ∂μ) = ∫ ξ, g ξ * (1-(charFun μ (r*(2*π*ξ))).re) := by
  let f (ξ ω : ℝ) := g ξ * (1-cos (ω*(r*(2*π*ξ))))
  have he (ω : ℝ) : (∫ ξ, f ξ ω) = H (r*ω) := by
    rw [hg]
    simp [f,mul_assoc,mul_left_comm]
  have hc (ξ : ℝ) : (∫ ω, f ξ ω ∂μ) = g ξ * (1-(charFun μ (r*(2*π*ξ))).re) := by
    unfold f
    rw [integral_const_mul,integral_sub (integrable_const _) (integrable_cos _),
      integral_const,probReal_univ,one_smul,integral_cos_eq_re_charFun]
  have hi : Integrable (Function.uncurry f) (volume.prod μ) := by
    apply (((g.integrable (μ := volume)).norm.mul_const (2:ℝ)).comp_fst μ).mono'
      (by dsimp [Function.uncurry,f]; fun_prop)
    filter_upwards with p
    simp only [Function.uncurry,f,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    linarith only [neg_one_le_cos (p.2*(r*(2*π*p.1)))]
  refine ⟨hi.integral_prod_right.congr (.of_forall he),
    hi.integral_prod_left.congr (.of_forall hc),?_⟩
  simp_rw [← he,← hc]
  exact (integral_integral_swap hi).symm

/-- Residual in the real characteristic function after subtracting
the leading fractional power. -/
def defect (μ : Measure ℝ) (A t : ℝ) : ℝ :=
  1 - (charFun μ t).re - A * |t|^(4/3:ℝ)

/-- Exact cancellation, including the normalization of the tail. -/
theorem integrable_pairing (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ))))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A r : ℝ) :
    Integrable (fun ω => H (r*ω)) μ ∧
    Integrable (fun ξ => g ξ * defect μ A (r*(2*π*ξ))) ∧
    (∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) * |r|^(4/3:ℝ) *
      (∫ u, H u * |u|^(-7/3:ℝ)) =
      ∫ ξ, g ξ * defect μ A (r*(2*π*ξ)) := by
  obtain ⟨hi,hj,he⟩ := probability_pairing hg μ r
  refine ⟨hi,?_⟩
  have hn := momentNormalizer_pos (show (0:ℝ) < 4/3 by norm_num) (by norm_num)
  have h (ξ : ℝ) : g ξ * defect μ A (r*(2*π*ξ)) =
      g ξ * (1 - (charFun μ (r*(2*π*ξ))).re) -
      (A * |r|^(4/3:ℝ)) * (g ξ * |2*π*ξ|^(4/3:ℝ)) := by
    rw [defect,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  have hv := (weighted_moment g (by norm_num : (0:ℝ) ≤ 4/3)).const_mul (A * |r|^(4/3:ℝ))
  simp_rw [h]
  refine ⟨hj.sub hv,?_⟩
  rw [integral_sub hj hv,integral_const_mul,he,(tail_pairing hg).2]
  field_simp

theorem pairing (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ))))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A r : ℝ) :
    Integrable (fun ω => H (r*ω)) μ ∧
    (∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) * |r|^(4/3:ℝ) *
      (∫ u, H u * |u|^(-7/3:ℝ)) =
      ∫ ξ, g ξ * defect μ A (r*(2*π*ξ)) := by
  obtain ⟨hi,_,he⟩ := integrable_pairing hg μ A r
  exact ⟨hi,he⟩

end Kpz.Profile.Frequency.FinitePart

