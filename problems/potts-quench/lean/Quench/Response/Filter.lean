module

public import Quench.Response.Calibration
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spacelike measurements and the resolvent probes

A smoothed commutator vanishing in the positive null quadrant stays zero after
integration against independent one-sided exponential weights. Applying this twice
produces the double resolvent. The smoothing is removed only at the last step.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal ComplexConjugate

namespace Quench

theorem spectral_sFinite {μ : Measure Cone} (hμ : Integrable weight μ) : SFinite μ := by
  let W := fun p => ENNReal.ofReal (weight p)
  have hw : Measurable W := weight_measurable.ennreal_ofReal
  have : IsFiniteMeasure (μ.withDensity W) := isFiniteMeasure_withDensity hμ.lintegral_lt_top.ne
  have he := withDensity_inv_same (μ := μ) hw
    (ae_of_all μ (fun p => (ENNReal.ofReal_pos.mpr (weight_pos p)).ne'))
    (ae_of_all μ (fun _ => ENNReal.ofReal_ne_top))
  rw [← he]
  infer_instance

/-- The null translations are r = X - T and s = X + T. -/
def wave (a r : ℝ) := exp (↑(a * r) * I)

def phase (p : Cone) (r s : ℝ) := wave p.1 r * wave (-(p.2 : ℝ)) s

theorem norm_wave (a r : ℝ) : ‖wave a r‖ = 1 := norm_exp_ofReal_mul_I _

theorem norm_phase (p : Cone) (r s : ℝ) : ‖phase p r s‖ = 1 := by
  rw [phase, norm_mul, norm_wave, norm_wave, mul_one]

theorem wave_add (a r s : ℝ) : wave a (r + s) = wave a r * wave a s := by
  simp only [wave, mul_add, ofReal_add, add_mul, Complex.exp_add]

theorem phase_add (p : Cone) (r s u v : ℝ) :
    phase p (r + u) (s + v) = phase p r s * phase p u v := by
  simp only [phase, wave_add, mul_mul_mul_comm (wave p.1 r)]

/-- Reality of a smeared Wightman function is the vanishing of the corresponding
commutator. The packet may be translated arbitrarily far into the spacelike quadrant. -/
def NoSignal (μ : Measure Cone) (M : Cone → ℂ) : Prop :=
  ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → conj (∫ p, phase p r s * M p ∂μ) =
    ∫ p, phase p r s * M p ∂μ

def evanescent (u v : ℝ) (p : Cone) : ℂ :=
  res (u * I) p.1 * res (-(v * I)) p.2

private def quadrant : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))

private instance quadrant_sFinite : SFinite quadrant := by
  unfold quadrant
  infer_instance

private def eWeight (u v : ℝ) (q : ℝ × ℝ) :=
  Real.exp (-u * q.1) * Real.exp (-v * q.2)

private theorem integral_wave (a : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ r : ℝ in Ioi 0, (Real.exp (-u * r) : ℂ) * wave a r =
    ((u : ℂ) - a * I)⁻¹ := by
  have ha : (-(u : ℂ) + a * I).re < 0 := by simpa using hu
  calc
    _ = ∫ r : ℝ in Ioi 0, exp ((-(u : ℂ) + a * I) * (r : ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      dsimp only
      rw [wave, ofReal_exp, ← Complex.exp_add, ofReal_mul, ofReal_mul, ofReal_neg]
      congr 1
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi ha, ofReal_zero, mul_zero, exp_zero,
        show -(u : ℂ) + a * I = -((u : ℂ) - a * I) by ring, neg_div_neg_eq, one_div]

private theorem integral_phase {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p : Cone) :
    ∫ q, (eWeight u v q : ℂ) * phase p q.1 q.2 ∂quadrant = evanescent u v p := by
  unfold quadrant eWeight phase
  simp only [ofReal_mul, mul_mul_mul_comm ((Real.exp _ : ℝ) : ℂ)]
  rw [integral_prod_mul (fun r => (Real.exp (-u * r) : ℂ) * wave p.1 r)
      (fun s => (Real.exp (-v * s) : ℂ) * wave (-(p.2 : ℝ)) s),
    integral_wave _ hu, integral_wave _ hv, evanescent, res, res, ← mul_inv, ← mul_inv,
    ofReal_neg]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

variable {μ : Measure Cone}

theorem evanescent_measurable (u v : ℝ) : Measurable (evanescent u v) := by
  unfold evanescent res
  fun_prop

/-- One exponential average of each translation. -/
theorem NoSignal.average [SFinite μ] {M : Cone → ℂ} (h : NoSignal μ M)
    (hm : Measurable M) (hi : Integrable M μ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    NoSignal μ (fun p => evanescent u v p * M p) ∧
      Integrable (fun p => evanescent u v p * M p) μ := by
  let F (r s : ℝ) (q : ℝ × ℝ) (p : Cone) :=
    (eWeight u v q : ℂ) * (phase p (r + q.1) (s + q.2) * M p)
  have hW : Integrable (eWeight u v) quadrant :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mul_prod
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv) 0)
  have hiF (r s : ℝ) : Integrable (Function.uncurry (F r s)) (quadrant.prod μ) := by
    refine (hW.mul_prod hi.norm).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      unfold F Function.uncurry eWeight phase wave
      fun_prop
    · refine ae_of_all _ fun q => ?_
      simp only [F, Function.uncurry, norm_mul, norm_phase, one_mul,
        Complex.norm_of_nonneg (by unfold eWeight; positivity : 0 ≤ eWeight u v q.1)]
      exact le_rfl
  have hF (r s : ℝ) (p : Cone) : ∫ q, F r s q p ∂quadrant =
      phase p r s * (evanescent u v p * M p) := by
    calc
      _ = ∫ q, (phase p r s * M p) * ((eWeight u v q : ℂ) * phase p q.1 q.2) ∂quadrant := by
        apply integral_congr_ae
        refine ae_of_all _ fun q => ?_
        simp only [F, phase_add]
        ring
      _ = _ := by rw [integral_const_mul, integral_phase hu hv]; ring
  constructor
  · intro r s hr hs
    simp_rw [← hF, ← integral_integral_swap (f := F r s) (hiF r s)]
    rw [← integral_conj]
    apply integral_congr_ae
    have hq : ∀ᵐ q ∂quadrant, 0 < q.1 ∧ 0 < q.2 := by
      unfold quadrant
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hq] with q hq'
    simp only [F, integral_const_mul, map_mul, conj_ofReal]
    rw [h _ _ (add_nonneg hr hq'.1.le) (add_nonneg hs hq'.2.le)]
  · have hj := (hiF 0 0).integral_prod_right
    simp only [Function.uncurry, hF] at hj
    simpa [phase, wave] using hj

theorem NoSignal.filtered [SFinite μ] {M : Cone → ℂ} (h : NoSignal μ M)
    (hm : Measurable M) (hi : Integrable M μ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    conj (∫ p, probe (u * I) (-(v * I)) p * M p ∂μ) =
      ∫ p, probe (u * I) (-(v * I)) p * M p ∂μ := by
  obtain ⟨h₁, hi₁⟩ := h.average hm hi hu hv
  have h₂ := (h₁.average ((evanescent_measurable _ _).mul hm) hi₁ hu hv).1
  simpa [phase, wave, probe, evanescent, sq, mul_assoc] using h₂ 0 0 le_rfl le_rfl

theorem front_of_positive (he : ∀ u v : ℝ, 0 < u → 0 < v →
    conj (reading μ (u * I) (-(v * I))) = reading μ (u * I) (-(v * I))) : Front μ := by
  intro d hd z hr hz
  have hp (u : ℝ) (hu : 0 < u) :
      reading μ (u * I) (d / (u * I)) = reading μ (-(u * I)) (d / -(u * I)) := by
    have h : (d : ℂ) / (u * I) = -(((d / u : ℝ) : ℂ) * I) := by
      rw [ofReal_div, div_mul_eq_div_div, div_eq_mul_inv _ I, inv_I, mul_neg]
    rw [div_neg, h]
    refine (he u (d / u) hu (div_pos hd hu)).symm.trans ?_
    rw [reading, reading, ← integral_conj]
    apply integral_congr_ae
    refine ae_of_all μ fun p => ?_
    simp [probe, res]
  have hrepr : (z.im : ℂ) * I = z := by simpa [hr] using re_add_im z
  rcases lt_trichotomy 0 z.im with h | h | h
  · simpa only [hrepr] using hp z.im h
  · exact False.elim (hz (by simpa [← h] using hrepr.symm))
  · simpa only [ofReal_neg, neg_mul, hrepr, neg_neg] using (hp (-z.im) (neg_pos.mpr h)).symm

/-- A sequence of packets approaching point resolution suffices for the front test.
All translations have nonnegative null coordinates. Integrability of the unsmoothed
spectrum itself is not required. -/
theorem front_of_packets (hμ : Integrable weight μ)
    (M : ℕ → Cone → ℂ) (hm : ∀ n, Measurable (M n)) (hi : ∀ n, Integrable (M n) μ)
    (hb : ∀ n p, ‖M n p‖ ≤ 1) (ht : ∀ p, Tendsto (fun n => M n p) atTop (𝓝 1))
    (hs : ∀ n, NoSignal μ (M n)) : Front μ := by
  have : SFinite μ := spectral_sFinite hμ
  apply front_of_positive
  intro u v hu hv
  let z := (u : ℂ) * I
  let w := -((v : ℂ) * I)
  have hr : 0 ≤ z.re := by simp [z]
  have hw : 0 ≤ w.re := by simp [w]
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu.ne') I_ne_zero
  have hw' : w ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (ofReal_ne_zero.mpr hv.ne') I_ne_zero)
  have hprobe : Integrable (probe z w) μ := by
    refine (hμ.const_mul (((1 + ‖z‖⁻¹) * (1 + ‖w‖⁻¹)) ^ 2)).mono' (probe_measurable _ _).aestronglyMeasurable ?_
    exact ae_of_all μ fun p => probe_bound (res_bound hr hz p.1) (res_bound hw hw' p.2)
  let Y (n : ℕ) := ∫ p, probe z w p * M n p ∂μ
  have lim : Tendsto Y atTop (𝓝 (reading μ z w)) := by
    refine tendsto_integral_of_dominated_convergence
      (F := fun n p => probe z w p * M n p) (f := probe z w) _
      (fun n => ((probe_measurable z w).mul (hm n)).aestronglyMeasurable) hprobe.norm ?_ ?_
    · refine fun n => ae_of_all μ fun p => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb n p)
    · exact ae_of_all μ fun p => by simpa using (ht p).const_mul (probe z w p)
  have lim' : Tendsto Y atTop (𝓝 (conj (reading μ z w))) := by
    refine ((continuous_conj.tendsto _).comp lim).congr' ?_
    exact Eventually.of_forall fun n => (hs n).filtered (hm n) (hi n) hu hv
  exact tendsto_nhds_unique lim' lim

end Quench
end
