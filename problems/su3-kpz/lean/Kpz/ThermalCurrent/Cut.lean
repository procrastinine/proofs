import Kpz.Fibre.Spectral
import Kpz.Fibre.SwapWard
import Kpz.LaxChain.FibreBasic

/-!
# Spectral consequences of transporting a spin across a cut

A row acts on the current by a contraction commuting with time evolution.
The change in the current is the time derivative of the spin transported
through the cut. Its spectral measure is therefore known on every Borel
set. The estimate inside an interval and the estimate away from it follow
from the same identity. No product state, reflection symmetry or fixed
current normalization is used.
-/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.ThermalCurrent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H} {x : H}

/-- The time derivative of a vector gives multiplication by frequency squared
on its spectral measure. In particular this applies in a moving frame by
taking the corresponding unitary group as the evolution. -/
theorem spectral_derivative (hv : Inputs.UGroup V) (hp : Inputs.SpecRes V P)
    {b y : H} (hd : ∀ t, HasDerivAt (fun u => V u b) (V t y) t) :
    (hp.sm b).withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = hp.sm y := by
  have h₁ : ∀ t, HasDerivAt (charFun (hp.sm b)) ⟪b, V t y⟫_ℂ t := by
    intro t
    rw [show charFun (hp.sm b) = (fun u => ⟪b, V u b⟫_ℂ) from funext (hp.charFun_sm b)]
    simpa using (hasDerivAt_const t b).inner ℂ (hd t)
  have h₂ : ∀ t, HasDerivAt (fun u => ⟪b, V u y⟫_ℂ) (-charFun (hp.sm y) t) t := by
    intro t
    have hident (z : H) (u : ℝ) : ⟪V (-u) z, y⟫_ℂ = ⟪z, V u y⟫_ℂ := by
      rw [← hv.adj, ContinuousLinearMap.adjoint_inner_left]
    have hd' : HasDerivAt (fun u => V (-u) b) (-(V (-t) y)) t := by
      simpa [Function.comp_def] using (hd (-t)).scomp t (hasDerivAt_id' t).neg
    simpa only [hident, inner_zero_right, inner_neg_left, zero_add, hp.charFun_sm] using
      hd'.inner ℂ (hasDerivAt_const t y)
  obtain ⟨hfin, hcf⟩ := Fibre.charFun_withDensity_sq
    (φ₁ := fun u => ⟪b, V u y⟫_ℂ) (φ₂ := fun t => -charFun (hp.sm y) t)
    h₁ h₂ (fun t => by rw [norm_neg]; exact norm_charFun_le t)
  have := isFiniteMeasure_withDensity hfin
  exact Measure.ext_of_charFun (funext fun t => (hcf t).trans (neg_neg _))

/-- A spin row on one momentum fibre. The sign convention is
\(\partial_t V(t)b=V(t)(T-1)x\), as in the cut equation. -/
structure Cut (V : ℝ → H →L[ℂ] H) (x : H) where
  T : H →L[ℂ] H
  b : H
  contraction : ‖T‖ ≤ 1
  commute : ∀ t, T * V t = V t * T
  flux : ∀ t, HasDerivAt (fun u => V u b) (V t (T x - x)) t

namespace Cut

variable (R : Cut V x) (hv : Inputs.UGroup V) (hp : Inputs.SpecRes V P)

include hv hp in
theorem derivative_mass {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ ω in B, ENNReal.ofReal (ω ^ 2) ∂hp.sm R.b) =
      ENNReal.ofReal (‖P B (R.T x - x)‖ ^ 2) := by
  rw [← withDensity_apply _ hB, spectral_derivative hv hp R.flux, hp.sm_apply _ hB]

include hv hp in
theorem window {w : ℝ} (hw : 0 ≤ w) :
    ‖P (Icc (-w) w) (R.T x - x)‖ ≤ w * ‖R.b‖ := by
  let B := Icc (-w) w
  have hB : MeasurableSet B := measurableSet_Icc
  have hm : ENNReal.ofReal (‖P B (R.T x - x)‖ ^ 2) ≤
      ENNReal.ofReal (w ^ 2) * hp.sm R.b univ := by
    rw [← R.derivative_mass hv hp hB]
    calc
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (w ^ 2) ∂hp.sm R.b := by
        apply setLIntegral_mono measurable_const
        intro ω hω
        apply ENNReal.ofReal_le_ofReal
        rw [← sq_abs ω]
        exact pow_le_pow_left₀ (abs_nonneg ω) (abs_le.mpr hω) _
      _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono (μ := hp.sm R.b) (subset_univ B)) _
  rw [hp.sm_apply _ MeasurableSet.univ, hp.univ, one_apply_eq_self,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at hm
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hm)

include hv hp in
theorem away {w : ℝ} (hw : 0 ≤ w) {B : Set ℝ} (hB : MeasurableSet B)
    (haway : ∀ ω ∈ B, w ≤ |ω|) :
    w * ‖P B R.b‖ ≤ 2 * ‖P B x‖ := by
  have hm : ENNReal.ofReal (w ^ 2) * hp.sm R.b B ≤
      ENNReal.ofReal (‖P B (R.T x - x)‖ ^ 2) := by
    rw [← R.derivative_mass hv hp hB, ← setLIntegral_const]
    apply setLIntegral_mono (by fun_prop)
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs ω]
    exact pow_le_pow_left₀ hw (haway ω hω) _
  rw [hp.sm_apply _ hB, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow] at hm
  have hb : w * ‖P B R.b‖ ≤ ‖P B (R.T x - x)‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp
      ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hm)
  refine hb.trans ?_
  rw [map_sub, ← mul_apply_eq_comp, ← hp.comm hv R.commute hB,
    mul_apply_eq_comp, two_mul]
  exact (norm_sub_le _ _).trans
    (add_le_add_left (norm_apply_le_of_norm_le_one _ R.contraction _) _)

end Cut
end Kpz.ThermalCurrent
