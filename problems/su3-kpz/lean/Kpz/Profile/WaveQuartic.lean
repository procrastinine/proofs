import Kpz.Profile.WaveQuarticMoments
import Kpz.Profile.WaveQuarticPairing
import Kpz.Profile.WaveFrequencyFinitePart

/-!
# Smooth frequency cutoffs and the quartic spin coefficient

The leading variance subtraction leaves a correction of order
`T^(-2/3)`. Its coefficient is a signed integral of the difference
between the cutoff and its value at the origin. The formula holds
for every real even Schwartz cutoff.
-/

noncomputable section

open MeasureTheory Real Filter Asymptotics SchwartzMap
open scoped Topology

namespace Kpz.Profile.Quartic

open Frequency.FinitePart Kpz.Transport

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ} {A B c : ℝ}

lemma quadratic_second (χ : 𝓢(ℝ,ℝ)) : iteratedDeriv 2 (quadratic χ) 0 = 2 * χ 0 := by
  rw [show (quadratic χ : ℝ → ℝ) = (fun u => u^2 * χ u) from funext (quadratic_apply χ)]
  rw [iteratedDeriv_fun_mul (f := fun u : ℝ => u^2) (g := χ) (by fun_prop)
    ((χ.contDiffAt 2).of_le (by norm_cast))]
  norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero,Nat.factorial]

private lemma quadratic_tail (χ : 𝓢(ℝ,ℝ)) (u : ℝ) :
    (quadratic χ u - iteratedDeriv 2 (quadratic χ) 0 * u^2/2) * |u|^(-11/3:ℝ) =
      (χ u - χ 0) * |u|^(-5/3:ℝ) := by
  by_cases hu : u = 0
  · simp [hu,quadratic_zero]
  rw [quadratic_apply,quadratic_second,
    show u^2 * χ u - 2 * χ 0 * u^2 / 2 = (χ u - χ 0) * |u|^2 by rw [sq_abs]; ring,
    mul_assoc,← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hu),
    show (2:ℝ) + (-11/3) = -5/3 by norm_num]

lemma integrable_correction (χ : 𝓢(ℝ,ℝ)) (he : Function.Even χ) :
    Integrable (fun u => (χ u - χ 0) * |u|^(-5/3:ℝ)) := by
  obtain ⟨g,hg⟩ := cosine_representation (quadratic χ) (quadratic_even he) (quadratic_zero χ)
  exact (corrected_pairing hg).1.congr (.of_forall (quadratic_tail χ))

/-- The two-term variance formula, with the same gain `c` as in
the spin expansion. In particular, taking a cutoff equal to one near
zero requires no hypothesis about a sharp truncation. -/
theorem cutoff_rate
    (hμ : ∀ t : ℝ, charFun μ t = (F (|t|^(2/3:ℝ)) : ℂ))
    (hc : 0 ≤ c)
    (hF : (fun k => F k - (1 - A*k^2 + B*k^4)) =O[𝓝 0] (fun k => |k|^(4+c)))
    (χ : 𝓢(ℝ,ℝ)) (he : Function.Even χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      |(∫ ω, ω^2 * χ (ω/T) ∂μ) -
        A / (2*momentNormalizer (4/3)) * T^(2/3:ℝ) * (∫ u, |u|^(-1/3:ℝ) * χ u) -
        nextCoefficient B * T^(-2/3:ℝ) * (∫ u, (χ u - χ 0) * |u|^(-5/3:ℝ))| ≤
        C * T^(-((2+2*c)/3)) := by
  obtain ⟨C,hC,hr⟩ := scale_rate hμ hc hF (quadratic χ) (quadratic_even he) (quadratic_zero χ)
  refine ⟨C,hC,fun T hT => ?_⟩
  have h := hr T⁻¹
  rw [show 8/3+2*c/3 = 2+(2+2*c)/3 by ring] at h
  have hx := cutoff_error hT h
  have hp : |T⁻¹|^(8/3:ℝ) / (T⁻¹)^2 = T^(-2/3:ℝ) := by
    rw [abs_of_pos (inv_pos.mpr hT),Real.inv_rpow hT.le,inv_pow,inv_div_inv,
      ← Real.rpow_two,← Real.rpow_sub hT,show (2:ℝ)-8/3 = -2/3 by norm_num]
  simp only [quadratic_tail] at hx
  rw [sub_div,mul_right_comm (A / (2*momentNormalizer (4/3))),subtract μ A χ hT,
    mul_div_assoc _ (|T⁻¹|^(8/3:ℝ)),hp,mul_right_comm (nextCoefficient B)] at hx
  exact hx

end Kpz.Profile.Quartic
