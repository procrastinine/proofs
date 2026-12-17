import Kpz.ThermalTransport.Laws
import Kpz.ThermalTransport.Symmetry

/-!
# From local spin conservation to the finite-temperature laws

The spin and current live in the same centered equilibrium representation.
The state fixes the normalization through the static spin susceptibility.
The unsymmetrized spectra are appropriate for estimates in the Hilbert
space, while the physical moments use the anticommutator.
-/

noncomputable section

open MeasureTheory Set Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A conserved spin density, its local current and positivity of the
equilibrium static susceptibility. -/
structure Charge (E : Equilibrium H) where
  q : H
  j : H
  spin : q ∈ E.core
  current : j ∈ E.core
  equation : ∀ t, HasDerivAt (fun s => E.U s q) (E.T (-1) (E.U t j) - E.U t j) t
  positive : 0 < ∑' x : ℤ, (⟪q,E.T x q⟫_ℂ).re

namespace Charge

variable {E : Equilibrium H} (A : Charge E)

/-- The real part of the equilibrium pairing is the symmetrized spin
correlation for Hermitian spins. -/
def correlation : Correlation where
  C t x := (⟪A.q,E.T x (E.U t A.q)⟫_ℂ).re
  summable t := by
    exact Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity))
      (E.summable_weighted A.spin A.spin t)
  positive := by simpa only [E.time_zero] using A.positive

theorem static (x : ℤ) : A.correlation.C 0 x = (⟪A.q,E.T x A.q⟫_ℂ).re := by
  simp only [correlation,E.time_zero]

theorem susceptibility : A.correlation.χ = ∑' x : ℤ, (⟪A.q,E.T x A.q⟫_ℂ).re := by
  simp only [Correlation.χ,A.static]

/-- The integrated current appearing in the transfer law is that of the
same spin and time evolution as the correlation. -/
def dynamics : Dynamics A.correlation H where
  T := E.T
  spin t := E.U t A.q
  current t := E.U t A.j
  zero := E.zero
  add := E.add
  mixed t x := by rw [E.time_zero]; rfl
  stationary t x := by rw [A.static,E.commute,E.group.inner_map]
  continuous := E.group.cont A.j
  equation := A.equation
  cluster v := by
    simpa only [Function.comp_def,Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp (E.cluster v v)

/-- Unsymmetrized local spin and current spectra before normalization. -/
def raw : Spectrum where
  S := E.μ A.q
  I := E.μ A.j
  finiteS _ := inferInstance
  finiteI _ := inferInstance
  ward := E.ward A.spin A.current A.equation
  spinBound := E.mass_bound A.spin
  currentEven n := E.even n A.current

/-- Both measures are divided by the static spin susceptibility. -/
def spectrum : Spectrum := A.raw.scale A.correlation.χ⁻¹

theorem spectral_current (k t : ℝ) :
    charFun (A.spectrum.I k) t = E.phi A.j A.j k t / A.correlation.χ := by
  change charFun (ENNReal.ofReal A.correlation.χ⁻¹ • E.μ A.j k) t = _
  rw [Fibre.charFun_smul',ENNReal.toReal_ofReal (inv_nonneg.mpr A.correlation.χ_pos.le),
    E.transform A.current,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem spectral_spin (k t : ℝ) :
    charFun (A.spectrum.S k) t = E.phi A.q A.q k t / A.correlation.χ := by
  change charFun (ENNReal.ofReal A.correlation.χ⁻¹ • E.μ A.q k) t = _
  rw [Fibre.charFun_smul',ENNReal.toReal_ofReal (inv_nonneg.mpr A.correlation.χ_pos.le),
    E.transform A.spin,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem weak : ThermalCurrent.Weak A.spectrum.I := by
  apply weak_of_charFun
  intro t
  simp_rw [A.spectral_current]
  exact (E.continuous_phi A.current A.current t).div_const _

theorem weak_spin : ThermalCurrent.Weak A.spectrum.S := by
  apply weak_of_charFun
  intro t
  simp_rw [A.spectral_spin]
  exact (E.continuous_phi A.spin A.spin t).div_const _

private theorem weak_symm (μ : ℝ → Measure ℝ) [∀ k, IsFiniteMeasure (μ k)]
    (hc : ∀ t, Continuous fun k => charFun (μ k) t) : ThermalCurrent.Weak (symmetrize μ) := by
  apply weak_of_charFun
  intro t
  simp_rw [charFun_symmetrize]
  exact ((hc t).add (Complex.continuous_conj.comp ((hc t).comp continuous_neg))).div_const _

theorem weak_symm_current : ThermalCurrent.Weak A.spectrum.symm.I := by
  apply weak_symm A.spectrum.I
  intro t
  simp_rw [A.spectral_current]
  exact (E.continuous_phi A.current A.current t).div_const _

theorem weak_symm_spin : ThermalCurrent.Weak A.spectrum.symm.S := by
  apply weak_symm A.spectrum.S
  intro t
  simp_rw [A.spectral_spin]
  exact (E.continuous_phi A.spin A.spin t).div_const _

theorem summable_wave (k t : ℝ) :
    Summable fun x : ℤ => ph k x * (A.correlation.C t x : ℂ) := by
  apply Summable.of_norm
  simpa only [norm_mul,norm_ph,one_mul,Complex.norm_real,Real.norm_eq_abs]
    using A.correlation.summable_abs t

/-- The full characteristic function of the anticommutator, without
assuming reflection invariance. -/
theorem fourier (k t : ℝ) :
    charFun (A.spectrum.symm.S k) t =
      (∑' x : ℤ, ph k x * (A.correlation.C t x : ℂ)) / A.correlation.χ := by
  change charFun (symmetrize A.spectrum.S k) t = _
  rw [charFun_symmetrize,A.spectral_spin,A.spectral_spin,map_div₀,Complex.conj_ofReal,
    ← add_div, div_right_comm]
  congr 1
  unfold Equilibrium.phi
  rw [Complex.conj_tsum,← (E.summable_phi A.spin A.spin k t).tsum_add
    (Complex.summable_conj.mpr (E.summable_phi A.spin A.spin (-k) t)),← tsum_div_const]
  refine tsum_congr fun m => ?_
  have hph : conj (ph (-k) m) = ph k m := by
    rw [← ph_neg]
    simp [ph]
  rw [map_mul,hph,← mul_add,Complex.add_conj]
  change _ = ph k m * ((⟪A.q,E.T m (E.U t A.q)⟫_ℂ).re : ℂ)
  push_cast
  ring

theorem transform : A.correlation.HasTransform A.spectrum.symm.S := by
  intro k t
  rw [integral_cos_eq_re_charFun,A.fourier,Complex.div_ofReal_re]
  congr 1
  rw [show ∀ z : ℂ, z.re = Complex.reCLM z from fun z => rfl,
    Complex.reCLM.map_tsum (A.summable_wave k t)]
  exact tsum_congr fun x => by
    change (ph k x * (A.correlation.C t x : ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Fibre.ph_re]

/-- It is enough to prove the current estimates in the original
unsymmetrized Hilbert space. -/
theorem laws (h : Arcs A.spectrum.currentMass) : Laws A.spectrum.symm A.correlation :=
  ThermalTransport.laws A.transform (A.spectrum.symm_arcs h)

end Charge
end Kpz.ThermalTransport
