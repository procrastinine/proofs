import Kpz.Profile.WaveFrequencyLaw
import Kpz.Transport.LogAverageKernel

/-!
# Recovering fractional frequency moments from the cosine response

The limiting frequency law has infinite variance. Positivity of the
cosine kernel allows one to deduce integrability of the fractional
moment directly from the characteristic function, without first
assuming any finite moments of the law.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

theorem cosine_moment {p : ℝ} (hp : 0 < p) (hp₂ : p < 2)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight p t) (Ioi 0)) :
    Integrable (fun x => |x|^p) (μ : Measure ℝ) ∧
    (∫ t in Ioi 0, (1-(charFun (μ : Measure ℝ) t).re)*weight p t) =
      momentNormalizer p * freqMoment μ p := by
  let f (x t : ℝ) := (1-cos (x*t))*weight p t
  let σ := volume.restrict (Ioi (0:ℝ))
  have hn (x t : ℝ) : 0 ≤ f x t :=
    mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (weight_nonneg _ _)
  have hf (t : ℝ) : (∫ x, f x t ∂μ) = (1-(charFun (μ : Measure ℝ) t).re)*weight p t := by
    unfold f
    rw [integral_mul_const,integral_sub (integrable_const _) (integrable_cos t),
      integral_cos_eq_re_charFun,integral_const,probReal_univ,one_smul]
  have he (x : ℝ) : (∫ t, f x t ∂σ) = |x|^p * momentNormalizer p := by
    simp_rw [f,mul_comm x]
    exact (fractionalKernel_dilate hp hp₂ x).2
  have hints : Integrable (Function.uncurry f) ((μ : Measure ℝ).prod σ) := by
    apply (integrable_prod_iff' (by dsimp [f,Function.uncurry,weight]; fun_prop)).mpr
    refine ⟨ae_of_all _ (fun t => ?_),hi.congr ?_⟩
    · exact ((integrable_const (1:ℝ)).sub (integrable_cos t)).mul_const (weight p t)
    exact ae_of_all _ fun t => by
      simp only [Function.uncurry,Real.norm_of_nonneg (hn _ _)]
      exact (hf t).symm
  refine ⟨(hints.integral_prod_left.div_const (momentNormalizer p)).congr ?_,?_⟩
  · exact ae_of_all _ fun x => by
      simp only [Function.uncurry,he]
      exact mul_div_cancel_right₀ _ (momentNormalizer_pos hp hp₂).ne'
  change (∫ t, (1-(charFun (μ : Measure ℝ) t).re)*weight p t ∂σ) = _
  simp_rw [← hf]
  rw [← integral_integral_swap hints]
  simp_rw [he]
  rw [integral_mul_const,mul_comm]
  rfl

end Frequency
end Kpz.Profile
