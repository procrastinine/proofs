import Kpz.Profile.LimitSpectrum
import Kpz.Fibre.L2

/-!
# Fourier uniqueness on the Brillouin zone

Use the normalized measure on (−π,π] and the positive exponential
for testing a Fourier coefficient. Equality of these integrals for
all integer modes implies almost everywhere equality for bounded
measurable functions, by Parseval on the interval.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


lemma normalized_integral (f : ℝ → ℂ) :
    (∫ k, f k ∂brillouin) = (2*π)⁻¹ • ∫ k in -π..π, f k := by
  rw [brillouin,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]

lemma brillouin_orthogonal (i j : ℤ) :
    (∫ k, Fibre.ph k i * Fibre.ph k (-j) ∂brillouin) = if j = i then 1 else 0 := by
  have h := integral_fourier_mul j i
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  rw [normalized_integral]
  simp only [fourier_coe_eq_ph,conj_ph] at h
  exact h

lemma coefficient_eq (f : ℝ → ℂ) (j : ℤ) :
    fourierCoeffOn (by linarith [pi_pos] : -π < π) f j =
      ∫ k, Fibre.ph k (-j) * f k ∂brillouin := by
  rw [fourierCoeffOn_eq_integral,normalized_integral,
    show π - -π = 2*π by ring,one_div]
  simp only [fourier_coe_eq_ph,smul_eq_mul]

lemma unique_zero {f : ℝ → ℂ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (he : ∀ j : ℤ, (∫ k, Fibre.ph k j * f k ∂brillouin) = 0) :
    ∀ᵐ k ∂brillouin, f k = 0 := by
  have hp : -π < π := by linarith [pi_pos]
  have hm : MemLp f 2 (volume.restrict (Ioc (-π) π)) :=
    MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  have hi : Integrable (fun x => ‖f x‖^2) (volume.restrict (Ioc (-π) π)) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact hm) two_ne_zero
  have hz := tsum_sq_fourierCoeffOn hp hm
  simp only [coefficient_eq,he,norm_zero,zero_pow two_ne_zero,tsum_zero,smul_eq_mul,
    intervalIntegral.integral_of_le hp.le] at hz
  have h0 := (mul_eq_zero.mp hz.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hp.ne'))
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h0
  unfold brillouin
  apply Measure.ae_smul_measure
  filter_upwards [ha] with k hk
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)

lemma unique_brillouin {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (hc : ∀ x, ‖g x‖ ≤ D)
    (he : ∀ j : ℤ, (∫ k, Fibre.ph k j * f k ∂brillouin) =
      ∫ k, Fibre.ph k j * g k ∂brillouin) : f =ᵐ[brillouin] g := by
  have hm (j : ℤ) {u : ℝ → ℂ} (hu : Measurable u) {M : ℝ} (h : ∀ k, ‖u k‖ ≤ M) :
      Integrable (fun k => Fibre.ph k j * u k) brillouin := by
    refine (integrable_const M).mono' ((Fibre.continuous_ph j).measurable.mul hu).aestronglyMeasurable ?_
    filter_upwards with k
    rw [norm_mul,Fibre.norm_ph,one_mul]
    exact h k
  have hs : ∀ j : ℤ, (∫ k, Fibre.ph k j * (f k - g k) ∂brillouin) = 0 := by
    intro j
    simp only [mul_sub]
    rw [integral_sub (hm _ hf hb) (hm _ hg hc),he,sub_self]
  have hu := unique_zero (hf.sub hg) (fun k => (norm_sub_le _ _).trans
    (add_le_add (hb k) (hc k))) hs
  exact hu.mono fun _ h => sub_eq_zero.mp h

end Kpz.Profile.Cut
