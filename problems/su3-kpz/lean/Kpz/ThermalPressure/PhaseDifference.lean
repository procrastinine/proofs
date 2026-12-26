import Kpz.ThermalPressure.RowSquare
import Kpz.ThermalPressure.DifferenceMoment

/-!
# Difference quotients of row phases

Along the real line the phase of a row is a real smooth function, and the
row is the exponential of `i` times this phase. The derivatives of the
phase are measurable on the spectrum, with mean bounds from the energy of
the row near the origin. Difference quotients of the phase therefore
approximate its derivatives in mean.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators ContDiff ENNReal

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {T B : ℝ} {f : ℂ → ℂ}

/-- The phase of a row along the real line. -/
def realPhase (F : Ω → ℂ → ℂ) (w : Ω) (y : ℝ) : ℝ := (stripPhase (F w) y).re

lemma real_strip (y : ℝ) : (y:ℂ) ∈ strip := by change |(y:ℂ).im| < 1/2; simp

lemma realPhase_smooth (h : PhasePath f) : ContDiff ℝ ∞ (fun y : ℝ => (stripPhase f y).re) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (h.lift (y:ℂ) (real_strip y)).contDiffAt.real_of_complex

lemma realPhase_exp (h : PhasePath f) (y : ℝ) :
    f y = Complex.exp (Complex.I * ((stripPhase f y).re : ℂ)) := by
  have hr : ((stripPhase f y).re : ℂ) = stripPhase f y :=
    Complex.ext (by simp) (by simp [h.real y])
  rw [hr,h.exponential _ (real_strip y)]

lemma realPhase_jet (ha : StripMean μ (fun w => stripPhase (F w))) (m : ℕ) (w : Ω) (y : ℝ) :
    iteratedDeriv m (realPhase F w) y = ((pathDerivative^[m]) (stripPhase (F w)) y).re := by
  unfold realPhase
  rw [StripMean.realJet (ha.analytic w),PhaseEnergy.jet_eq ha (real_strip y)]

lemma realPhase_measurable (ha : StripMean μ (fun w => stripPhase (F w))) (m : ℕ) :
    Measurable (fun p : Ω × ℝ => iteratedDeriv m (realPhase F p.1) p.2) := by
  simp_rw [realPhase_jet ha]
  exact ((PhaseEnergy.jet_mean ha m).measurable.comp
    (measurable_fst.prodMk measurable_snd.complex_ofReal)).re

lemma lintegral_le_half {g : Ω → ℂ} (hg : Integrable (fun w => ‖g w‖^2) μ) {C : ℝ}
    (hC : ∫ w, ‖g w‖^2 ∂μ ≤ C) :
    ∫⁻ w, ‖(g w).re‖ₑ ∂μ ≤ ENNReal.ofReal ((μ.real univ + C)/2) := by
  have hi : Integrable (fun w => (1 + ‖g w‖^2)/2) μ := ((integrable_const 1).add hg).div_const 2
  calc ∫⁻ w, ‖(g w).re‖ₑ ∂μ ≤ ∫⁻ w, ENNReal.ofReal ((1 + ‖g w‖^2)/2) ∂μ := by
        refine lintegral_mono fun w => ?_
        rw [Real.enorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ := Complex.abs_re_le_norm (g w)
        nlinarith [sq_nonneg (‖g w‖ - 1)]
    _ = ENNReal.ofReal (∫ w, (1 + ‖g w‖^2)/2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun w => by positivity)).symm
    _ ≤ ENNReal.ofReal ((μ.real univ + C)/2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div,integral_add (integrable_const 1) hg,integral_const,smul_eq_mul,mul_one]
        linarith

/-- Mean bound for the derivatives of order at least one of the real phase near the origin. -/
lemma realPhase_moment (h : PhaseEnergy μ F T B) (hT : 1/2 ≤ T)
    (ha : StripMean μ (fun w => stripPhase (F w))) (m : ℕ) {y : ℝ}
    (hy : |y| ≤ PhaseEnergy.jetRadius (m+1)) :
    ∫⁻ w, ‖iteratedDeriv (m+1) (realPhase F w) y‖ₑ ∂μ ≤
      ENNReal.ofReal ((μ.real univ + PhaseEnergy.jetCost (m+1) * B)/2) := by
  have hz : ‖(y:ℂ)‖ ≤ PhaseEnergy.jetRadius (m+1) := by rwa [Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨hi,hb⟩ := h.jet_succ hT ha m hz
  simp_rw [realPhase_jet ha]
  exact lintegral_le_half hi hb

/-- Mean bound for the first derivative of the real phase on the whole real line. -/
lemma realPhase_slope (h : PhaseEnergy μ F T B) (hT : 0 ≤ T) (y : ℝ) :
    ∫⁻ w, ‖deriv (realPhase F w) y‖ₑ ∂μ ≤ ENNReal.ofReal (PhaseEnergy.slope μ B) := by
  obtain ⟨hi,hb⟩ := h.derivative (t := 0) (z := y) hT (by simp)
  have he (w : Ω) : deriv (realPhase F w) y = (deriv (stripPhase (F w)) y).re :=
    ((h.phase w).lift (y:ℂ) (real_strip y)).differentiableAt.hasDerivAt.real_of_complex.deriv
  simp_rw [he]
  calc ∫⁻ w, ‖(deriv (stripPhase (F w)) y).re‖ₑ ∂μ ≤ ∫⁻ w, ‖deriv (stripPhase (F w)) y‖ₑ ∂μ :=
        lintegral_mono fun w => by
          rw [Real.enorm_eq_ofReal_abs,← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)
    _ = ENNReal.ofReal (∫ w, ‖deriv (stripPhase (F w)) y‖ ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun w => norm_nonneg _)]
        simp_rw [ofReal_norm_eq_enorm]
    _ ≤ ENNReal.ofReal (PhaseEnergy.slope μ B) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simpa using hb

end Kpz.ThermalPressure
