import Kpz.ThermalTransport.Charge
import Kpz.Transport.ClockRepresentation
import Kpz.ZeroMomentum.Split

/-!
# The second spatial moment as an integral of the equilibrium current

At positive temperature the total mass of the static spin spectrum is
momentum dependent. We apply the Ward identity to the change from the
initial state and use weak continuity only for the current.
-/

noncomputable section

open MeasureTheory Filter Kpz.ZeroMomentum
open scoped Topology

namespace Kpz.ThermalTransport

theorem Spectrum.departure_current (X : Spectrum) (k t : ℝ) :
    X.departure k t = Dk k ^ 2 / 2 * ∫ ω, kernT t ω ∂X.I k := by
  have h := congrArg (fun μ : Measure ℝ => ∫ ω, kernT t ω ∂μ) (X.ward k)
  rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun ω : ℝ => ENNReal.ofReal (ω ^ 2) from by fun_prop)
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top),
    integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h
  rw [div_mul_eq_mul_div,← h,← integral_div]
  apply integral_congr_ae
  filter_upwards with ω
  rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), one_sub_cos_eq]
  ring

theorem Correlation.second_current (Y : Correlation) {X : Spectrum}
    (hf : Y.HasTransform X.S) (hc : ThermalCurrent.Weak X.I) (t : ℝ) :
    Y.moment 2 t = ∫ ω, kernT t ω ∂X.I 0 := by
  have hD : Tendsto (fun k : ℝ => Dk k ^ 2 / k ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have h := (tendsto_one_sub_cos_div 1).const_mul 2
    rw [show (2 : ℝ) * (1 ^ 2 / 2) = 1 by norm_num] at h
    refine h.congr fun k => ?_
    rw [Fibre.Dk_sq, mul_one]
    ring
  have hI : Tendsto (fun k => ∫ ω, kernT t ω ∂X.I k) (𝓝[≠] 0)
      (𝓝 (∫ ω, kernT t ω ∂X.I 0)) :=
    ((hc (kernB t)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun k => X.departure k t / k^2) (𝓝[≠] 0)
      (𝓝 (1 * (∫ ω, kernT t ω ∂X.I 0) / 2)) := by
    refine ((hD.mul hI).div_const 2).congr fun k => ?_
    rw [X.departure_current]
    ring
  have he := tendsto_nhds_unique (Y.tendsto_second hf t) h
  linarith

namespace Charge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : Equilibrium H} (A : Charge E)

/-- The static subtraction is included in the definition of the moment. -/
theorem second_triangular {t : ℝ} (ht : 0 ≤ t) :
    A.correlation.moment 2 t =
      (2 * ∫ s in (0:ℝ)..t, (t-s) * (E.phi A.j A.j 0 s).re) / A.correlation.χ := by
  rw [A.correlation.second_current A.transform A.weak_symm_current,
    Transport.integral_kernT_eq_triangular _ _ ht,mul_div_assoc,← intervalIntegral.integral_div]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change (t-s) * (charFun (symmetrize A.spectrum.I 0) s).re = _
  rw [charFun_symmetrize,neg_zero,A.spectral_current,Complex.div_ofNat_re,Complex.add_re,
    Complex.conj_re,Complex.div_ofReal_re]
  ring

end Charge

end Kpz.ThermalTransport
