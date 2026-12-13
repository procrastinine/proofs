import Kpz.Profile.WaveStepResolution
import Kpz.Profile.WaveStepCentralWindow

/-!
# The central slope from microscopic observations

The same shrinking widths work for the finite and divergent slopes.
In the central region the averaged charge is uniformly positive
regardless of the law near frequency zero.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.Step

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

variable {δ σ : ℝ}

def aperture (σ t : ℝ) := |t|^(-σ)

def correctedObservation (q : Matrix (Fin d) (Fin d) ℂ)
    (μ : ProbabilityMeasure ℝ) (σ t : ℝ) :=
  localAverage q t (aperture σ t) 0 - (μ : Measure ℝ).real {0}/(2*aperture σ t)

lemma aperture_pos (σ : ℝ) {t : ℝ} (ht : t ≠ 0) : 0 < aperture σ t := by
  unfold aperture
  positivity

lemma aperture_tendsto (hσ : 0 < σ) : Tendsto (aperture σ) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_rpow_neg_atTop hσ).comp tendsto_abs_atTop_atTop,?_⟩
  exact (eventually_gt_atTop (0:ℝ)).mono fun _ ht => aperture_pos _ ht.ne'

lemma aperture_large (hσ' : σ < δ/6) :
    Tendsto (fun t => (aperture σ t)^3 * |t|^(δ/2)) atTop atTop := by
  have he := (tendsto_rpow_atTop (show 0 < -σ*3+δ/2 by linarith)).comp
    tendsto_abs_atTop_atTop
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def,aperture]
  rw [Real.rpow_add (abs_pos.mpr ht.ne'),← Real.rpow_mul_natCast (abs_nonneg _)]
  norm_num

theorem Convergence.local_positive (hδ : Convergence q (profile μ) δ)
    (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ : ℝ, 0 < σ → σ < δ/6 →
      ∀ᶠ t in atTop, ∀ x : ℝ, |x+aperture σ t/2| ≤ aperture σ t →
        c ≤ localAverage q t (aperture σ t) x := by
  obtain ⟨C,_,he⟩ := hδ.local_rate h hd hH h0 ht hμ
  have hp := h.momentCoefficient_pos hd hH h0 ht zero_lt_one (by norm_num)
  let c := signConstant/(2*(3+momentCoefficient G 1))/2
  have hc : 0 < c := by have := signConstant_pos; unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro σ hσ hσ'
  have hr := (tendsto_const_nhds (x := C)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (aperture_large hσ'))
  have ha := (tendsto_nhdsWithin_iff.mp (aperture_tendsto hσ)).1
  filter_upwards [eventually_gt_atTop (0:ℝ),hr.eventually_lt_const hc,
    ha.eventually_lt_const zero_lt_one] with t ht' hE ha'
  intro x hx
  have hp' := aperture_pos σ ht'.ne'
  have hm := expectedWindow_positive h hd hH h0 ht hμ hp' hx
  have hu : 2*c ≤ signConstant/(2*(3*aperture σ t+momentCoefficient G 1)) := by
    unfold c
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_left signConstant_pos.le (by positivity) (by linarith)
  have hw := (he t ht'.ne' _ hp' x).trans hE.le
  linarith [(abs_le.mp hw).1]

lemma Convergence.corrected_error (hδ : Convergence q (profile μ) δ)
    (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hσ' : σ < δ/6) :
    Tendsto (fun t => correctedObservation q μ σ t - correctedWindow μ (aperture σ t))
      atTop (𝓝 0) := by
  have hp := profile_integrable (first_frequency h hd hH h0 ht hμ)
  obtain ⟨C,_,he⟩ := hδ.local_rate h hd hH h0 ht hμ
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop
    (Real.tendsto_sqrt_atTop.comp (aperture_large hσ')))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  have ha := aperture_pos σ ht'.ne'
  have hj := he t ht'.ne' _ ha 0
  rw [expectedWindow_eq h.continuous (h.even hd hH h0 ht) (h.integrable hd hH h0 ht)
    hμ,windowAverage_zero μ ha hp] at hj
  rw [Real.norm_eq_abs,correctedObservation,correctedWindow,sub_div]
  simpa only [sub_sub_sub_cancel_right,Function.comp_apply] using hj

theorem Convergence.observation (hδ : Convergence q (profile μ) δ)
    (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hσ : 0 < σ) (hσ' : σ < δ/6) :
    (Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
      Tendsto (correctedObservation q μ σ) atTop (𝓝 (centreValue μ))) ∧
    (¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
      Tendsto (correctedObservation q μ σ) atTop atTop) := by
  have he := hδ.corrected_error h hd hH h0 ht hμ hσ'
  have hp := profile_integrable (first_frequency h hd hH h0 ht hμ)
  constructor
  · intro hi
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using
      he.add ((correctedWindow_finite μ hp hi).comp (aperture_tendsto hσ))
  intro hi
  simpa only [Function.comp_def,sub_add_cancel] using
    he.add_atTop ((correctedWindow_infinite μ hp hi).comp (aperture_tendsto hσ))

theorem Convergence.local_dichotomy (hδ : Convergence q (profile μ) δ)
    (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hσ : 0 < σ) (hσ' : σ < δ/6) :
    ((μ : Measure ℝ) {0} = 0 → Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
      Tendsto (fun t => localAverage q t (aperture σ t) 0) atTop (𝓝 (centreValue μ)) ∧
        0 < centreValue μ) ∧
    ((μ : Measure ℝ) {0} ≠ 0 ∨ ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
      Tendsto (fun t => localAverage q t (aperture σ t) 0) atTop atTop) := by
  have ho := hδ.observation h hd hH h0 ht hμ hσ hσ'
  constructor
  · intro hz hi
    have he := (measureReal_eq_zero_iff (by finiteness)).mpr hz
    refine ⟨(ho.1 hi).congr' ?_,centreValue_pos μ hz hi⟩
    exact .of_forall fun t => by simp [correctedObservation,he]
  intro hh
  by_cases hz : (μ : Measure ℝ) {0} = 0
  · have he := (measureReal_eq_zero_iff (by finiteness)).mpr hz
    exact (ho.2 (hh.resolve_left (not_not.mpr hz))).congr'
      (.of_forall fun t => by simp [correctedObservation,he])
  have hp : 0 < (μ : Measure ℝ).real {0} :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff
      (by finiteness)).mp hz))
  have he := hδ.corrected_error h hd hH h0 ht hμ hσ'
  have ht' := ((windowLimit_tendsto μ).comp (aperture_tendsto hσ)).div_const 2
  have hn := ht'.pos_mul_atTop (by positivity)
    (tendsto_inv_nhdsGT_zero.comp (aperture_tendsto hσ))
  refine (he.add_atTop hn).congr' ?_
  filter_upwards with t
  simp only [correctedObservation,correctedWindow,Function.comp_apply]
  ring

end Kpz.Profile.Step

namespace Kpz.Profile

open Step

/-- The width exponent may be any σ strictly between zero and δ/6.
Both the uniform estimate and the local lower bound are independent
of any density assumption. -/
theorem exchange_window {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) (δ C c : ℝ),
      StrongLimit q G ∧ FrequencyLaw G μ ∧ Convergence q (profile μ) δ ∧
      0 < δ ∧ 0 < C ∧ 0 < c ∧
      (∀ t : ℝ, t ≠ 0 → ∀ a : ℝ, 0 < a → ∀ x : ℝ,
        |localAverage q t a x - expectedWindow G a x| ≤ C / √(a^3 * |t|^(δ/2))) ∧
      ∀ σ : ℝ, 0 < σ → σ < δ/6 →
        (∀ᶠ t in atTop, ∀ x : ℝ, |x+aperture σ t/2| ≤ aperture σ t →
          c ≤ localAverage q t (aperture σ t) x) ∧
        ((μ : Measure ℝ) {0} = 0 → Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
          Tendsto (fun t => localAverage q t (aperture σ t) 0) atTop (𝓝 (centreValue μ)) ∧
            0 < centreValue μ) ∧
        ((μ : Measure ℝ) {0} ≠ 0 ∨ ¬ Integrable (fun ω => (radius ω)⁻¹) (μ : Measure ℝ) →
          Tendsto (fun t => localAverage q t (aperture σ t) 0) atTop atTop) := by
  obtain ⟨G,μ,δ,h,hμ,_,hδ,_⟩ := exchange_step hd hH h0 ht
  obtain ⟨C,hC,he⟩ := hδ.local_rate h hd hH h0 ht hμ
  obtain ⟨c,hc,hp⟩ := hδ.local_positive h hd hH h0 ht hμ
  exact ⟨G,μ,δ,C,c,h,hμ,hδ,hδ.pos,hC,hc,he,fun σ hσ hσ' =>
    ⟨hp σ hσ hσ',hδ.local_dichotomy h hd hH h0 ht hμ hσ hσ'⟩⟩

end Kpz.Profile
