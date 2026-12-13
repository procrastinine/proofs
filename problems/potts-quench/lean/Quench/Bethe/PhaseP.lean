module

public import Quench.Bethe.Dressing
public import Quench.Rapidities.Angle
public import Quench.Rapidities.RationalSlope

/-!
# The positive averaging kernel for every critical angle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {γ a : ℝ}

/-- Rescaling the bare phase derivative gives the resolvent multiplier
after a single convolution with the thermodynamic density. -/
def phaseP (γ : ℝ) := phaseDensity (π*γ/(π-γ)) (1/2)

theorem phaseP_range (hg : 0 ≤ γ) (he : γ ≤ π/2) :
    0 ≤ π*γ/(π-γ) ∧ 2*(π*γ/(π-γ))*(1/2) ≤ π := by
  have hp : 0 < π-γ := by linarith [pi_pos]
  constructor
  · positivity
  · field_simp
    linarith

@[simp] theorem phaseP_zero : phaseP 0 = rational (1/2) := by simp [phaseP]

theorem phaseP_integrable (hg : 0 ≤ γ) (he : γ ≤ π/2) : Integrable (phaseP γ) :=
  phaseDensity_integrable (phaseP_range hg he).1 (by norm_num) (phaseP_range hg he).2

theorem phaseP_nonneg (hg : 0 ≤ γ) (he : γ ≤ π/2) : ∀ x, 0 ≤ phaseP γ x :=
  phaseDensity_nonneg (phaseP_range hg he).1 (by norm_num) (phaseP_range hg he).2

theorem phaseP_mass (hg : 0 ≤ γ) (he : γ ≤ π/2) :
    (∫ x, phaseP γ x) = (π-2*γ)/(π-γ) := by
  have hp : 0 < π-γ := by linarith [pi_pos]
  rw [phaseP,phaseDensity_mass (phaseP_range hg he).1 (by norm_num) (phaseP_range hg he).2]
  field_simp
  ring

theorem phaseP_unit (hg : 0 ≤ γ) (he : γ ≤ π/2) : (∫ x, phaseP γ x) ≤ 1 := by
  have hp : 0 < π-γ := by linarith [pi_pos]
  rw [phaseP_mass hg he]
  exact (div_le_one hp).2 (by linarith)

theorem phaseP_even (γ : ℝ) : Function.Even (phaseP γ) := phaseDensity_even _ _

theorem phaseDensity_diff (hg : 0 ≤ γ) (ha : 0 < a) (hb : 2*γ*a ≤ π) :
    Differentiable ℝ (phaseDensity γ a) := by
  rcases hg.eq_or_lt with h|h
  · rw [← h,phaseDensity_zero]; exact rational_diff ha
  unfold phaseDensity
  simp only [h.ne',ite_false]
  fun_prop (disch := intro x; exact (mul_pos pi_pos (angle_gap h ha hb x)).ne')

theorem phaseP_diff (hg : 0 ≤ γ) (he : γ ≤ π/2) : Differentiable ℝ (phaseP γ) :=
  phaseDensity_diff (phaseP_range hg he).1 (by norm_num) (phaseP_range hg he).2

end Quench.Bethe
end
