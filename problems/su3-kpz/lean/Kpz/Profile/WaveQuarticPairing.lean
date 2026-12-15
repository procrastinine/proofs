import Kpz.Profile.WaveQuarticPower

/-!
# Pairing a fourth-order expansion with frequency tests

The second density is tested against the function with its quadratic
term removed. This subtraction is local in the derivatives of the
test, so it also applies when the support includes zero.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Quartic

open Frequency.FinitePart Kpz.Transport

variable {H g : 𝓢(ℝ,ℝ)}

/-- The compensated integral exists even if the second derivative
of the test at zero is nonzero. -/
theorem corrected_pairing
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ)))) :
    Integrable (fun u => (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ)) ∧
    (∫ u, (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ)) =
      -((∫ ξ, g ξ * |2*π*ξ|^(8/3:ℝ)) * (2*π / (√3 * Gamma (11/3)))) := by
  obtain ⟨hi,he⟩ := kernel_pairing (Q := correction) (by unfold correction; fun_prop)
    correction_nonneg (by norm_num : (0:ℝ) ≤ 8/3) correction_integral
    (H := fun u => iteratedDeriv 2 H 0 * u^2/2 - H u) (corrected_representation hg)
  have hh (u : ℝ) : (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ) =
      -((iteratedDeriv 2 H 0 * u^2/2 - H u) * |u|^(-11/3:ℝ)) := by ring
  simp only [hh,integral_neg,he]
  exact ⟨hi.neg,trivial⟩

theorem corrected_identity
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ))))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (A B r : ℝ) :
    (∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) *
      (∫ u, H u * |u|^(-7/3:ℝ)) * |r|^(4/3:ℝ) -
      nextCoefficient B * (∫ u, (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ)) *
        |r|^(8/3:ℝ) =
      ∫ ξ, g ξ * residual μ A B (r*(2*π*ξ)) := by
  obtain ⟨_,hi,he⟩ := integrable_pairing hg μ A r
  have hh (ξ : ℝ) : g ξ * residual μ A B (r*(2*π*ξ)) =
      g ξ * defect μ A (r*(2*π*ξ)) + (B * |r|^(8/3:ℝ)) * (g ξ * |2*π*ξ|^(8/3:ℝ)) := by
    rw [residual,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  simp only [hh]
  rw [integral_add hi ((weighted_moment g (by norm_num : (0:ℝ) ≤ 8/3)).const_mul _),
    integral_const_mul,mul_right_comm (A / (2*momentNormalizer (4/3))),he,
    (corrected_pairing hg).2]
  linear_combination (∫ ξ, g ξ * |2*π*ξ|^(8/3:ℝ)) * |r|^(8/3:ℝ) * nextCoefficient_mul B

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {A B c : ℝ}

theorem scale_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hc : 0 ≤ c)
    (hF : (fun k => F k - (1 - A*k^2 + B*k^4)) =O[𝓝 0] (fun k => |k|^(4+c)))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      |(∫ ω, H (r*ω) ∂μ) - A / (2*momentNormalizer (4/3)) *
        (∫ u, H u * |u|^(-7/3:ℝ)) * |r|^(4/3:ℝ) -
        nextCoefficient B * (∫ u, (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ)) *
          |r|^(8/3:ℝ)| ≤ C * |r|^(8/3+2*c/3) := by
  obtain ⟨g,hg⟩ := cosine_representation H he h₀
  obtain ⟨C,hC,hr⟩ := integrate_power (by linarith : 0 ≤ 8/3+2*c/3)
    (residual_bound hc (residual_power hμ hF)) g
  refine ⟨C,hC,fun r => ?_⟩
  rw [corrected_identity hg]
  exact hr r

/-- Both coefficients of an even Schwartz frequency test. The first
is fixed by the quadratic term in the response and the second by the
quartic term. -/
theorem test_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hc : 0 ≤ c)
    (hF : (fun k => F k - (1 - A*k^2 + B*k^4)) =O[𝓝 0] (fun k => |k|^(4+c)))
    (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
      |(∫ ω, H (|k|^(3/2:ℝ)*ω) ∂μ) / k^2 -
        A / (2*momentNormalizer (4/3)) * (∫ u, H u * |u|^(-7/3:ℝ)) -
        nextCoefficient B * (∫ u, (H u - iteratedDeriv 2 H 0 * u^2/2) * |u|^(-11/3:ℝ)) *
          k^2| ≤ C * |k|^(2+c) := by
  obtain ⟨C,hC,hr⟩ := scale_rate hμ hc hF H he h₀
  refine ⟨C,hC,fun k hk => ?_⟩
  rw [show 2+c = 1+(1+c) by ring]
  apply momentum_error (F := fun r => ∫ ω, H (r*ω) ∂μ) _ k hk
  rw [show 2+2*(1+c)/3 = 8/3+2*c/3 by ring]
  exact hr

end Kpz.Profile.Quartic
