module

public import Quench.Thermal.Transfer

/-!
# A single positive phase measurement

An exponentially damped squared distance from the required phase
detects the congruence on the whole transfer spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def phaseFactor (x : ℝ) (p : Transfer) :=
  exp (↑(((p.1:ℝ) - x - p.2)*π) * I)

def phaseError (x : ℝ) (p : Transfer) :=
  decay 1 ((p.1:ℝ) + |(p.2:ℝ)|) * ‖phaseFactor x p - 1‖ ^ 2

variable {ρ : Measure Transfer} {x b : ℝ} {p : Transfer}

theorem phaseFactor_one : phaseFactor x p = 1 ↔ ClassAt x p := by
  rw [phaseFactor,Complex.exp_eq_one_iff,ClassAt]
  apply exists_congr
  intro n
  have he : (n:ℂ) * (2 * ↑π * I) = ↑((2*(n:ℝ))*π)*I := by push_cast;ring
  rw [he,mul_left_inj' I_ne_zero,ofReal_inj,mul_left_inj' Real.pi_ne_zero]

theorem phaseError_zero : phaseError x p = 0 ↔ ClassAt x p := by
  rw [phaseError,mul_eq_zero,or_iff_right (decay_pos _ _).ne',sq_eq_zero_iff,
    norm_eq_zero,sub_eq_zero,phaseFactor_one]

theorem phaseError_nonneg (x : ℝ) (p : Transfer) : 0 ≤ phaseError x p :=
  mul_nonneg (decay_pos _ _).le (sq_nonneg _)

theorem phaseError_bound (x : ℝ) (p : Transfer) :
    phaseError x p ≤ transferHeat 1 p * 4 := by
  have hn : ‖phaseFactor x p - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [phaseFactor,norm_exp_ofReal_mul_I,norm_one]
    norm_num
  refine mul_le_mul ?_ (by nlinarith [norm_nonneg (phaseFactor x p - 1)]) (sq_nonneg _)
    (decay_pos _ _).le
  rw [transferHeat,decay,decay,Real.exp_le_exp]
  linarith [abs_nonneg (p.2:ℝ)]

theorem TransferGrowth.error_integrable (h : TransferGrowth ρ b) (x : ℝ) :
    Integrable (phaseError x) ρ := by
  refine ((h.integrable 1 one_pos).mul_const 4).mono' (by
    apply Measurable.aestronglyMeasurable;unfold phaseError phaseFactor decay;fun_prop)
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (phaseError_nonneg x p)]
  exact phaseError_bound x p

theorem phase_iff (h : TransferGrowth ρ b) (x : ℝ) :
    Phase ρ x ↔ (∫ p, phaseError x p ∂ρ) = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (phaseError_nonneg x) (h.error_integrable x)]
  exact ⟨fun hp => hp.mono fun _ hu => phaseError_zero.mpr hu,
    fun hp => hp.mono fun _ hu => phaseError_zero.mp hu⟩

end Quench.Thermal
end
