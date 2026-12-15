import Kpz.Profile.WaveFrequencyFinitePartRemainder

/-!
# Even tests of the spin frequency law

For a spin response `F`, the characteristic function of its frequency
law is `F (|t|^(2/3))`. We use this identity alone to transfer a local
remainder in `F` to every even Schwartz test vanishing at the origin.
The transfer preserves the gain in the exponent of the momentum.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Frequency.FinitePart

open Kpz.Transport Kpz.Setting

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {A ε : ℝ}

/-- Subtracting the density of the leading tail leaves an error
smaller than the square of the frequency scale. -/
theorem scale_limit
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => 1 - F k - A*k^2) =o[𝓝 0] (fun k => k^3))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    Tendsto (fun r : ℝ =>
      ((∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) * |r|^(4/3:ℝ) *
        (∫ u, H u * |u|^(-7/3:ℝ))) / r^2) (𝓝 0) (𝓝 0) := by
  obtain ⟨g,hg⟩ := cosine_representation H he h₀
  apply (integral_small (defect_small hμ hF) g).congr'
  exact .of_forall fun r => by simp only [(pairing hg μ A r).2]

theorem scale_power
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hε : 0 ≤ ε)
    (hF : (fun k => 1 - F k - A*k^2) =O[𝓝 0] (fun k => |k|^(3+ε)))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |(∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) * |r|^(4/3:ℝ) *
        (∫ u, H u * |u|^(-7/3:ℝ))| ≤ C * |r|^(2+2*ε/3) := by
  obtain ⟨g,hg⟩ := cosine_representation H he h₀
  obtain ⟨C,hC,h⟩ := integral_power (by linarith : 2 ≤ 2+2*ε/3) (defect_power hμ hF) g
  refine ⟨C,hC,fun r => ?_⟩
  rw [(pairing hg μ A r).2]
  exact h r

/-- In momentum coordinates the normalized error is little-o of `|k|`. -/
theorem test_limit
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => 1 - F k - A*k^2) =o[𝓝 0] (fun k => k^3))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    Tendsto (fun k : ℝ =>
      ((∫ ω, H (|k|^(3/2:ℝ)*ω) ∂μ) / k^2 -
        A / (2*momentNormalizer (4/3)) * (∫ u, H u * |u|^(-7/3:ℝ))) / |k|)
        (𝓝 0) (𝓝 0) := by
  have hp : Tendsto (fun k : ℝ => |k|^(3/2:ℝ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun k : ℝ => |k|^(3/2:ℝ)) := by fun_prop
    simpa only [abs_zero,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)] using h.tendsto 0
  apply ((scale_limit hμ hF H he h₀).comp hp).congr'
  filter_upwards with k
  simp only [Function.comp_apply,scale_factor]
  rw [← Real.rpow_mul_natCast (abs_nonneg k) _ 2,show (3/2:ℝ)*(2:ℕ) = (3:ℕ) by norm_num,
    Real.rpow_natCast,pow_succ |k| 2,sq_abs]
  by_cases hk : k = 0
  · simp [hk]
  field_simp

omit [IsProbabilityMeasure μ] in
private theorem normalize (H : ℝ → ℝ) (C : ℝ)
    (h : ∀ r : ℝ,
      |(∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) * |r|^(4/3:ℝ) *
        (∫ u, H u * |u|^(-7/3:ℝ))| ≤ C * |r|^(2+2*ε/3))
    (k : ℝ) (hk : k ≠ 0) :
    |(∫ ω, H (|k|^(3/2:ℝ)*ω) ∂μ) / k^2 -
      A / (2*momentNormalizer (4/3)) * (∫ u, H u * |u|^(-7/3:ℝ))| ≤ C * |k|^(1+ε) := by
  have ht := momentum_error (F := fun r => ∫ ω, H (r*ω) ∂μ)
    (A := A / (2*momentNormalizer (4/3)) * (∫ u, H u * |u|^(-7/3:ℝ)))
    (B := 0) (ε := ε) (C := C) ?_ k hk
  · simpa only [zero_mul,sub_zero] using ht
  · intro r
    rw [zero_mul,sub_zero,mul_right_comm]
    exact h r

/-- One exponent works for all even Schwartz tests vanishing at zero.
Only the constant depends on the test. -/
theorem test_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hε : 0 ≤ ε)
    (hF : (fun k => 1 - F k - A*k^2) =O[𝓝 0] (fun k => |k|^(3+ε)))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
    |(∫ ω, H (|k|^(3/2:ℝ)*ω) ∂μ) / k^2 -
      A / (2*momentNormalizer (4/3)) * (∫ u, H u * |u|^(-7/3:ℝ))| ≤ C * |k|^(1+ε) := by
  obtain ⟨C,hC,h⟩ := scale_power hμ hε hF H he h₀
  exact ⟨C,hC,normalize H C h⟩

/-- The same estimate for the trigonometric test defining the original response. -/
theorem cosine_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hε : 0 ≤ ε)
    (hF : (fun k => 1 - F k - A*k^2) =O[𝓝 0] (fun k => |k|^(3+ε))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
    |(∫ ω, 1 - cos (|k|^(3/2:ℝ)*ω) ∂μ) / k^2 -
      A / (2*momentNormalizer (4/3)) * (∫ u, (1-cos u) * |u|^(-7/3:ℝ))| ≤ C * |k|^(1+ε) := by
  obtain ⟨C,hC,h⟩ := defect_bound (by linarith : 2 ≤ 2+2*ε/3) (defect_power hμ hF)
  refine ⟨C,hC.le,normalize (fun u => 1 - cos u) C ?_⟩
  intro r
  have hk := (kernel 1).2
  simp only [mul_one,abs_one,Real.one_rpow,one_mul] at hk
  simp only [hk,mul_comm r]
  rw [integral_sub (integrable_const _) (integrable_cos _),
    integral_const,probReal_univ,one_smul,integral_cos_eq_re_charFun]
  have hn := momentNormalizer_pos (show (0:ℝ) < 4/3 by norm_num) (by norm_num)
  convert (h r) using 2
  unfold defect
  field_simp

end Kpz.Profile.Frequency.FinitePart
