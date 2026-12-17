import Kpz.ThermalTransport.Wave

/-!
# Thermal spectral measures and time derivatives

Absolute summability of the local pairings lets us differentiate the
spatial Fourier series. Two derivatives, one on each argument, identify
the spectral measure of a local commutator with the original measure
multiplied by frequency squared.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {a b v w : H}

theorem deriv_right (ha : a ∈ E.core) (hv : v ∈ E.core) (hw : w ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s v) (E.U t w) t) (k t : ℝ) :
    HasDerivAt (E.phi a v k) (E.phi a w k t) t := by
  obtain ⟨f,hf,h⟩ := E.decay a ha w hw (|t|+1)
  have ht : t ∈ Set.Ioo (-(|t|+1)) (|t|+1) := by rw [Set.mem_Ioo,← abs_lt]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m t => ph k m * ⟪a,E.T m (E.U t v)⟫_ℂ)
    (g' := fun m t => ph k m * ⟪a,E.T m (E.U t w)⟫_ℂ)
    hf isOpen_Ioo isPreconnected_Ioo (fun m s _ => ?_)
    (fun m s hs => ?_) ht (E.summable_phi ha hv k t) ht
  · have h₂ := ((E.T m).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)
    simpa using ((hasDerivAt_const s a).inner ℂ h₂).const_mul (ph k m)
  · rw [norm_mul,norm_ph,one_mul]
    have hb := h m s (abs_lt.mpr hs).le
    exact hb.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hb)
      (le_add_of_nonneg_right (sq_nonneg _)))

theorem deriv_left (hb : b ∈ E.core) (hv : v ∈ E.core) (hw : w ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s v) (E.U t w) t) (k t : ℝ) :
    HasDerivAt (E.phi v b k) (-E.phi w b k t) t := by
  obtain ⟨f,hf,h⟩ := E.decay w hw b hb (|t|+1)
  have ht : t ∈ Set.Ioo (-(|t|+1)) (|t|+1) := by rw [Set.mem_Ioo,← abs_lt]; linarith
  unfold phi
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m t => ph k m * ⟪v,E.T m (E.U t b)⟫_ℂ)
    (g' := fun m t => -(ph k m * ⟪w,E.T m (E.U t b)⟫_ℂ))
    hf isOpen_Ioo isPreconnected_Ioo (fun m s _ => ?_)
    (fun m s hs => ?_) ht (E.summable_phi hv hb k t) ht
  · have h₁ : HasDerivAt (fun u => E.U (-u) v) (-(E.U (-s) w)) s := by
      simpa [Function.comp_def] using (hd (-s)).scomp s (hasDerivAt_id' s).neg
    simpa only [map_zero,inner_zero_right,zero_add,inner_neg_left,E.inner_U,neg_neg,
      E.commute,mul_neg] using (h₁.inner ℂ (hasDerivAt_const s (E.T m b))).const_mul (ph k m)
  · rw [norm_neg,norm_mul,norm_ph,one_mul]
    have hb := h m s (abs_lt.mpr hs).le
    exact hb.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hb)
      (le_add_of_nonneg_right (sq_nonneg _)))

/-- Spectral measure at one momentum before dividing by susceptibility. -/
def μ (v : H) (k : ℝ) := Fibre.bochnerMeasure (E.phi v v k)

instance finite (v : H) (k : ℝ) : IsFiniteMeasure (E.μ v k) := by
  unfold μ; infer_instance

theorem transform (hv : v ∈ E.core) (k t : ℝ) :
    charFun (E.μ v k) t = E.phi v v k t := by
  obtain ⟨w,hw,hd⟩ := E.generator v hv
  exact Fibre.charFun_bochnerMeasure
    (continuous_iff_continuousAt.mpr fun t => (E.deriv_right hv hv hw hd k t).continuousAt)
    (E.phi_posdef hv k) t

/-- This identity holds at every momentum. -/
theorem spectral_derivative (hv : v ∈ E.core) (hw : w ∈ E.core)
    (hd : ∀ t, HasDerivAt (fun s => E.U s v) (E.U t w) t) (k : ℝ) :
    (E.μ v k).withDensity (fun ω => ENNReal.ofReal (ω^2)) = E.μ w k := by
  have h₁ (t : ℝ) : HasDerivAt (charFun (E.μ v k)) (E.phi v w k t) t := by
    rw [funext (E.transform hv k)]
    exact E.deriv_right hv hv hw hd k t
  obtain ⟨hfin,hcf⟩ := Fibre.charFun_withDensity_sq
    (φ₁ := E.phi v w k) (φ₂ := fun t => -E.phi w w k t)
    h₁ (E.deriv_left hw hv hw hd k) (fun t => by
      rw [norm_neg,← E.transform hw]; exact norm_charFun_le t)
  have := isFiniteMeasure_withDensity hfin
  exact Measure.ext_of_charFun (funext fun t => by rw [hcf,neg_neg,E.transform hw])

end Kpz.ThermalTransport.Equilibrium
