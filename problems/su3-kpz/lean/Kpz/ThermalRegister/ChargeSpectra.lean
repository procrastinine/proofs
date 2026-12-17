import Kpz.Fibre.Chain
import Kpz.ThermalTransport.Charge

/-!
# The current spectrum is fixed by the spin spectrum

At a momentum with nonzero lattice difference the Ward identity
determines the current measure. Continuity of its characteristic
function in momentum gives uniqueness also at the exceptional
momenta. This applies to two different equilibrium realizations
and to both the original and symmetrized measures.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport

namespace Spectrum

theorem eq_of_spin {X Y : Spectrum} (hs : X.S = Y.S)
    (hx : ∀ t, Continuous fun k => charFun (X.I k) t)
    (hy : ∀ t, Continuous fun k => charFun (Y.I k) t) : X = Y := by
  have h (t : ℝ) : (fun k => charFun (X.I k) t) = (fun k => charFun (Y.I k) t) := by
    apply ((hx t).ae_eq_iff_eq volume (hy t)).mp
    filter_upwards [Fibre.ae_Dk_ne_zero] with k hk
    have e : ENNReal.ofReal (Dk k^2) • X.I k = ENNReal.ofReal (Dk k^2) • Y.I k := by
      rw [← X.ward,← Y.ward,hs]
    have hc := congrArg (fun μ : Measure ℝ => charFun μ t) e
    simp only [Fibre.charFun_smul',ENNReal.toReal_ofReal (sq_nonneg _)] at hc
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk)) hc
  have hi : X.I = Y.I :=
    funext fun k => Measure.ext_of_charFun (funext fun t => congrFun (h t) k)
  cases X
  cases Y
  simp_all only

theorem upper_of_symm (X : Spectrum) (h : UpperArc X.symm.currentMass) :
    UpperArc X.currentMass := by
  intro δ hδ
  obtain ⟨C,w₀,hC,h₀,hb⟩ := h δ hδ
  refine ⟨2*C,w₀,by positivity,h₀,?_⟩
  intro k w hw hw'
  have ht := hb k w hw hw'
  rw [X.symm_currentMass] at ht
  have hp : 0 ≤ X.currentMass (-k) w := measureReal_nonneg
  linarith

end Spectrum

namespace Charge

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {E : Equilibrium H} {F : Equilibrium K}

lemma current_continuous (A : Charge E) (t : ℝ) :
    Continuous fun k => charFun (A.spectrum.I k) t := by
  simp_rw [A.spectral_current]
  exact (E.continuous_phi A.current A.current t).div_const _

lemma symm_current_continuous (A : Charge E) (t : ℝ) :
    Continuous fun k => charFun (A.spectrum.symm.I k) t := by
  change Continuous fun k => charFun (symmetrize A.spectrum.I k) t
  simp_rw [charFun_symmetrize]
  exact ((A.current_continuous t).add
    (Complex.continuous_conj.comp ((A.current_continuous t).comp continuous_neg))).div_const _

variable {A : Charge E} {B : Charge F}

/-- The complex spin kernel determines both normalized unsymmetrized measures. -/
theorem spectrum_eq_of_pair
    (h : ∀ (t : ℝ) (x : ℤ), ⟪A.q,E.T x (E.U t A.q)⟫_ℂ = ⟪B.q,F.T x (F.U t B.q)⟫_ℂ) :
    A.spectrum = B.spectrum := by
  have he : A.correlation.χ = B.correlation.χ := by
    unfold Correlation.χ Charge.correlation
    simp only [h]
  refine Spectrum.eq_of_spin ?_ A.current_continuous B.current_continuous
  exact funext fun k => Measure.ext_of_charFun (funext fun t => by
    rw [A.spectral_spin,B.spectral_spin,he]
    simp only [Equilibrium.phi,h])

/-- Equality of the real spin kernels suffices for the symmetrized
current and spin measures, including the current at zero momentum. -/
theorem symm_eq_of_correlation (h : A.correlation = B.correlation) :
    A.spectrum.symm = B.spectrum.symm := by
  refine Spectrum.eq_of_spin ?_ A.symm_current_continuous B.symm_current_continuous
  exact funext fun k => Measure.ext_of_charFun (funext fun t => by rw [A.fourier,B.fourier,h])

theorem upper_of_correlation (h : A.correlation = B.correlation)
    (hu : UpperArc B.spectrum.currentMass) : UpperArc A.spectrum.currentMass := by
  apply Spectrum.upper_of_symm
  rw [symm_eq_of_correlation h]
  exact B.spectrum.symm_upper hu

theorem laws_of_correlation (h : A.correlation = B.correlation)
    (hl : Laws B.spectrum.symm B.correlation) : Laws A.spectrum.symm A.correlation := by
  rw [symm_eq_of_correlation h,h]
  exact hl

end Charge

end Kpz.ThermalTransport
