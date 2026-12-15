import Kpz.Profile.WaveFrequencyFinitePartFourth
import Kpz.Profile.WaveFrequencyFinitePartTests

/-!
# Vanishing finite part of the frequency second moment

Suppose the spin response has a quadratic expansion with remainder
little-o of the cube of the momentum. After subtraction of the
homogeneous tail, the second moment with a smooth cutoff tends to
zero. A power improvement of the response gives a power rate.
The cutoff can be any even Schwartz function. No sharp cutoff or
finite second moment of the frequency itself is required.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Frequency.FinitePart

open Kpz.Transport Kpz.Setting

variable {μ : Measure ℝ} {F : ℝ → ℝ} {A ε : ℝ}

def quadratic (χ : 𝓢(ℝ,ℝ)) : 𝓢(ℝ,ℝ) :=
  smulLeftCLM ℝ (fun u : ℝ => u^2) χ

theorem quadratic_apply (χ : 𝓢(ℝ,ℝ)) (u : ℝ) : quadratic χ u = u^2 * χ u := by
  unfold quadratic
  rw [smulLeftCLM_apply_apply (by fun_prop),smul_eq_mul]

theorem quadratic_even {χ : 𝓢(ℝ,ℝ)} (he : Function.Even χ) :
    Function.Even (quadratic χ) := by
  intro u
  rw [quadratic_apply,quadratic_apply,he,neg_sq]

theorem quadratic_zero (χ : 𝓢(ℝ,ℝ)) : quadratic χ 0 = 0 := by
  simp [quadratic_apply]

private theorem tail (χ : 𝓢(ℝ,ℝ)) (u : ℝ) :
    quadratic χ u * |u|^(-7/3:ℝ) = |u|^(-1/3:ℝ) * χ u := by
  by_cases hu : u = 0
  · simp [hu,quadratic_zero,Real.zero_rpow (by norm_num : (-1/3:ℝ) ≠ 0)]
  rw [quadratic_apply,mul_right_comm,← sq_abs,← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hu),
    show (2:ℝ) + (-7/3) = -1/3 by norm_num]

private theorem rescale (χ : 𝓢(ℝ,ℝ)) (T ω : ℝ) :
    quadratic χ (T⁻¹*ω) = (T⁻¹)^2 * (ω^2 * χ (ω/T)) := by
  rw [quadratic_apply,mul_pow,div_eq_inv_mul,mul_assoc]

theorem subtract (μ : Measure ℝ) (A : ℝ) (χ : 𝓢(ℝ,ℝ)) {T : ℝ} (hT : 0 < T) :
    ((∫ ω, quadratic χ (T⁻¹*ω) ∂μ) -
        A / (2*momentNormalizer (4/3)) * |T⁻¹|^(4/3:ℝ) *
          (∫ u, quadratic χ u * |u|^(-7/3:ℝ))) / (T⁻¹)^2 =
      (∫ ω, ω^2 * χ (ω/T) ∂μ) - A / (2*momentNormalizer (4/3)) * T^(2/3:ℝ) *
        (∫ u, |u|^(-1/3:ℝ) * χ u) := by
  have hp : |T⁻¹|^(4/3:ℝ) / (T⁻¹)^2 = T^(2/3:ℝ) := by
    rw [abs_of_pos (inv_pos.mpr hT),Real.inv_rpow hT.le,inv_pow,inv_div_inv,
      ← Real.rpow_two,← Real.rpow_sub hT,show (2:ℝ)-4/3=2/3 by norm_num]
  simp only [rescale,tail,integral_const_mul]
  rw [sub_div,mul_div_cancel_left₀ _ (pow_ne_zero _ (inv_ne_zero hT.ne')),← hp]
  ring

variable [IsProbabilityMeasure μ]

theorem integrable_cutoff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (χ : 𝓢(ℝ,ℝ)) (he : Function.Even χ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω => ω^2 * χ (ω/T)) μ ∧ Integrable (fun u => |u|^(-1/3:ℝ) * χ u) := by
  obtain ⟨g,hg⟩ := cosine_representation (quadratic χ) (quadratic_even he) (quadratic_zero χ)
  refine ⟨?_,(tail_pairing hg).1.congr (.of_forall fun u => tail χ u)⟩
  apply ((pairing hg μ 0 T⁻¹).1.const_mul ((T⁻¹)^2)⁻¹).congr
  filter_upwards with ω
  rw [rescale,inv_mul_cancel_left₀ (pow_ne_zero _ (inv_ne_zero hT.ne'))]

/-- The finite part vanishes for every even Schwartz cutoff as soon
as the spin remainder is little-o of the cube of the momentum. -/
theorem cutoff_limit
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hF : (fun k => 1 - F k - A*k^2) =o[𝓝 0] (fun k => k^3))
    (χ : 𝓢(ℝ,ℝ)) (he : Function.Even χ) :
    Tendsto (fun T : ℝ => (∫ ω, ω^2 * χ (ω/T) ∂μ) -
      A / (2*momentNormalizer (4/3)) * T^(2/3:ℝ) *
        (∫ u, |u|^(-1/3:ℝ) * χ u)) atTop (𝓝 0) := by
  have h := scale_limit hμ hF (quadratic χ) (quadratic_even he) (quadratic_zero χ)
  apply (h.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact subtract μ A χ hT

/-- A gain of `ε` powers of the momentum gives a decay exponent of `2ε/3`
in the frequency cutoff. -/
theorem cutoff_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hε : 0 ≤ ε)
    (hF : (fun k => 1 - F k - A*k^2) =O[𝓝 0] (fun k => |k|^(3+ε)))
    (χ : 𝓢(ℝ,ℝ)) (he : Function.Even χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
    |(∫ ω, ω^2 * χ (ω/T) ∂μ) - A / (2*momentNormalizer (4/3)) * T^(2/3:ℝ) *
      (∫ u, |u|^(-1/3:ℝ) * χ u)| ≤ C * T^(-(2*ε/3):ℝ) := by
  obtain ⟨C,hC,h⟩ := scale_power hμ hε hF (quadratic χ) (quadratic_even he) (quadratic_zero χ)
  refine ⟨C,hC,fun T hT => ?_⟩
  rw [← subtract μ A χ hT]
  exact cutoff_error hT (h T⁻¹)

end Kpz.Profile.Frequency.FinitePart
