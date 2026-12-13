module

public import Quench.Response.Balance

/-!
# Positive momentum measures from odd energy filters

An odd function of energy that is nonnegative at positive energies can
be used to filter the commutator. For a passive spectrum this procedure
gives an ordinary positive measure on momentum. It dominates both signs
of any energy band on which the filter has a positive lower bound.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ENNReal

namespace Quench

structure OddFilter (ν : Measure Lab) (H : ℝ → ℝ) : Prop where
  measurable : Measurable H
  odd : ∀ E, H (-E) = -H E
  positive : ∀ E, 0 < E → 0 ≤ H E
  integrable : Integrable (fun q => H q.2) ν

def positivePart (ν : Measure Lab) (H : ℝ → ℝ) :=
  (imbalance ν).withDensity (fun q => ENNReal.ofReal (H q.2))

def filtered (ν : Measure Lab) (H : ℝ → ℝ) :=
  (positivePart ν H).map Prod.fst + (positivePart ν H).map (fun q => -q.1)

variable {ν : Measure Lab} {H : ℝ → ℝ}

theorem OddFilter.zero (h : OddFilter ν H) : H 0 = 0 := by
  have he := h.odd 0
  rw [neg_zero] at he
  linarith

theorem OddFilter.part_finite (h : OddFilter ν H) : IsFiniteMeasure (positivePart ν H) :=
  isFiniteMeasure_withDensity (h.integrable.mono_measure (imbalance_le ν)).lintegral_lt_top.ne

theorem OddFilter.finite (h : OddFilter ν H) : IsFiniteMeasure (filtered ν H) := by
  have := h.part_finite
  unfold filtered
  infer_instance

theorem OddFilter.part_integral (h : OddFilter ν H) (F : Lab → ℂ) :
    (∫ q, F q ∂positivePart ν H) = ∫ q, (H q.2 : ℂ)*F q ∂imbalance ν := by
  rw [positivePart, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun q : Lab => H q.2) from h.measurable.comp measurable_snd).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [imbalance_upward ν] with q hq
  rw [ENNReal.toReal_ofReal (h.positive _ hq), real_smul]

variable [IsFiniteMeasure ν]

theorem OddFilter.integral (h : OddFilter ν H) (hv : Passive ν) {F : ℝ → ℂ}
    (hm : Measurable F) {C : ℝ} (hb : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, F p ∂filtered ν H) = ∫ q, (H q.2:ℂ)*(F q.1 + F (-q.1)) ∂ν := by
  have := h.part_finite
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable F μ :=
    (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hf (q : Lab) : ‖F q.1 + F (-q.1)‖ ≤ C+C :=
    (norm_add_le _ _).trans (add_le_add (hb _) (hb _))
  have hm' : Measurable (fun q : Lab => (H q.2:ℂ)*(F q.1 + F (-q.1))) := by
    have hh := h.measurable
    fun_prop
  have hj : Integrable (fun q : Lab => (H q.2:ℂ)*(F q.1 + F (-q.1))) ν := by
    refine (h.integrable.norm.mul_const (C+C)).mono' hm'.aestronglyMeasurable ?_
    exact ae_of_all _ fun q => by
      rw [norm_mul,norm_real]
      exact mul_le_mul_of_nonneg_left (hf q) (norm_nonneg _)
  have hmneg : Measurable (fun q : Lab => -q.1) := measurable_fst.neg
  have hi₁ : Integrable (fun q => F q.1) (positivePart ν H) :=
    (hi _).comp_measurable measurable_fst
  have hi₂ : Integrable (fun q => F (-q.1)) (positivePart ν H) :=
    (hi _).comp_measurable hmneg
  rw [filtered,integral_add_measure (hi _) (hi _),
    integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map hmneg.aemeasurable hm.aestronglyMeasurable,
    ← integral_add hi₁ hi₂,h.part_integral]
  exact hv.integral_odd hj hm' (fun q => by
    simp only [Prod.fst_neg,Prod.snd_neg,h.odd,neg_neg,ofReal_neg];ring)
    (fun q hq => by simp [hq,h.zero])

theorem OddFilter.real_integral (h : OddFilter ν H) (hv : Passive ν) {F : ℝ → ℝ}
    (hm : Measurable F) {C : ℝ} (hb : ∀ p, ‖F p‖ ≤ C) :
    (∫ p, F p ∂filtered ν H) = ∫ q, H q.2*(F q.1 + F (-q.1)) ∂ν := by
  apply Complex.ofReal_injective
  simpa only [← integral_complex_ofReal, ofReal_mul, ofReal_add] using
    h.integral hv (F := fun p => (F p : ℂ)) (by fun_prop)
      (C := C) (fun p => by rw [norm_real]; exact hb p)

theorem OddFilter.mass (h : OddFilter ν H) (hv : Passive ν) :
    (filtered ν H).real univ = 2 * ∫ q, H q.2 ∂ν := by
  have := h.finite
  have he := h.real_integral hv (F := fun _ => 1) measurable_const
    (fun _ => le_refl (‖(1:ℝ)‖))
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul,one_add_one_eq_two,integral_mul_const,mul_comm]
    using he

theorem OddFilter.coefficient (h : OddFilter ν H) (hv : Passive ν) (n : ℝ) (j : ℤ) :
    spatialCoefficient (filtered ν H) n j =
      ∫ q, (H q.2 : ℂ) * (wave q.1 (j/n) + wave (-q.1) (j/n)) ∂ν :=
  h.integral hv (F := fun p => wave p (j/n)) (by unfold wave; fun_prop)
    (fun _ => (norm_wave _ _).le)

theorem OddFilter.block (h : OddFilter ν H) (hv : Passive ν)
    {C : ℝ} (hb : ∀ E, H E ≤ C) (n k : ℝ) (m : ℕ) :
    (∫ p, blockSquare n k m p ∂filtered ν H) ≤
      C * ((∫ p, blockSquare n k m p ∂rowMeasure ν) +
        ∫ p, blockSquare n (-k) m p ∂rowMeasure ν) := by
  have hi (u : ℝ) : Integrable (blockSquare n u m) (rowMeasure ν) :=
    siteSquare_integrable _ _ _ _
  have hm (u : ℝ) : Continuous (blockSquare n u m) := siteSquare_continuous _ _ _ _
  have hp (u p : ℝ) : 0 ≤ blockSquare n u m p := sq_nonneg _
  have he (u : ℝ) : (∫ p, blockSquare n u m p ∂rowMeasure ν) =
      ∫ q, blockSquare n u m q.1 ∂ν :=
    integral_map measurable_fst.aemeasurable (hm u).aestronglyMeasurable
  have hs (p : ℝ) : ‖blockSquare n k m p‖ ≤ (m:ℝ)^2 := by
    rw [Real.norm_of_nonneg (hp _ _)]
    simpa only [Finset.card_range,blockSquare] using
      siteSquare_upper n k (Finset.range m) (fun j => (j:ℤ)) p
  have hj (u : ℝ) : Integrable (fun q => blockSquare n u m q.1) ν :=
    (hi u).comp_measurable measurable_fst
  rw [h.real_integral hv (hm k).measurable hs,he,he,
    ← integral_add (hj k) (hj (-k)),
    ← integral_const_mul]
  have h₁ : Integrable (fun q : Lab => H q.2 *
      (blockSquare n k m q.1 + blockSquare n k m (-q.1))) ν := by
    have hh := h.measurable
    refine (h.integrable.norm.mul_const ((m:ℝ)^2 + (m:ℝ)^2)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    exact ae_of_all _ fun q => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (hs _) (hs _))) (norm_nonneg _)
  apply integral_mono h₁ (((hj k).add (hj (-k))).const_mul C)
  intro q
  simp only [Pi.add_apply,blockSquare,siteSquare_even]
  exact mul_le_mul_of_nonneg_right (hb _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem OddFilter.mass_block (h : OddFilter ν H) (hv : Passive ν) (n k : ℝ) (m : ℕ) :
    (∫ p, blockSquare n k m p ∂filtered ν H) ≤ (2 * ∫ q, H q.2 ∂ν) * (m:ℝ)^2 := by
  have := h.finite
  rw [← h.mass hv,← smul_eq_mul,← integral_const]
  refine integral_mono (siteSquare_integrable _ _ _ _) (integrable_const _) (fun p => ?_)
  simpa only [Finset.card_range,blockSquare] using siteSquare_upper n k (Finset.range m) (fun j => (j:ℤ)) p

omit [IsFiniteMeasure ν] in
theorem weighted_imbalance {δ : ℝ} {S : Set Lab}
    (hs : MeasurableSet S) (hb : ∀ q ∈ S, δ ≤ H |q.2|) :
    ENNReal.ofReal δ * imbalance ν S ≤ positivePart ν H S := by
  rw [positivePart,withDensity_apply _ hs,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (imbalance_upward ν)] with q hq hp
  exact ENNReal.ofReal_le_ofReal (by simpa only [abs_of_pos hp] using hb q hq)

theorem OddFilter.dominates (h : OddFilter ν H) (hv : Passive ν)
    {S : Set Lab} (hs : MeasurableSet S) (he : ∀ q ∈ S, 1 ≤ |q.2|)
    {δ : ℝ} (hd : 0 < δ) (hb : ∀ q ∈ S, δ ≤ H |q.2|) {k : ℝ} (hp : S ⊆ strip k) :
    ν S ≤ ENNReal.ofReal (2/δ * (filtered ν H).real (momentumInterval k 1)) := by
  let T := (Neg.neg : Lab → Lab) ⁻¹' S
  have ht : MeasurableSet T := hs.preimage measurable_neg
  have hT (q) (hq : q ∈ T) : 1 ≤ |q.2| := by
    simpa only [Prod.snd_neg,abs_neg] using he (-q) hq
  have hT' (q) (hq : q ∈ T) : δ ≤ H |q.2| := by
    simpa only [Prod.snd_neg,abs_neg] using hb (-q) hq
  have hs' : ν S ≤ forward ν S + reversed ν T := by
    rw [forward,reversed,Measure.restrict_apply hs,Measure.restrict_apply ht,
      Measure.map_apply measurable_neg (ht.inter upward_measurable)]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro q hq
    rcases lt_or_ge 0 q.2 with hj | hj
    · exact Or.inl ⟨hq,hj⟩
    have hu := he q hq
    rw [abs_of_nonpos hj] at hu
    right
    exact ⟨show -q ∈ T by simpa [T] using hq,show 0 < (-q).2 by rw [Prod.snd_neg]; linarith⟩
  have h₁ : ν S ≤ (imbalance ν S + imbalance ν T) + (imbalance ν S + imbalance ν T) := by
    refine hs'.trans ?_
    rw [add_add_add_comm (imbalance ν S) (imbalance ν T)]
    exact add_le_add (hv.retained hs he) ((hv.positive T).trans (hv.retained ht hT))
  have h₂ : ENNReal.ofReal δ * (imbalance ν S + imbalance ν T) ≤
      filtered ν H (momentumInterval k 1) := by
    rw [mul_add,filtered,add_apply,Measure.map_apply measurable_fst (momentumInterval_measurable _ _),
      Measure.map_apply (show Measurable (fun q : Lab => -q.1) by fun_prop)
        (momentumInterval_measurable _ _)]
    exact add_le_add ((weighted_imbalance (ν := ν) hs hb).trans (measure_mono hp))
      ((weighted_imbalance (ν := ν) ht hT').trans (measure_mono (fun q hq => hp (show -q ∈ S from hq))))
  have := h.finite
  have h₃ : ENNReal.ofReal δ * ν S ≤ filtered ν H (momentumInterval k 1) +
      filtered ν H (momentumInterval k 1) := by
    refine (mul_le_mul_right h₁ _).trans ?_
    rw [mul_add]
    exact add_le_add h₂ h₂
  have h₄ := ENNReal.toReal_mono (by finiteness) h₃
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h₄
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν S)]
  apply ENNReal.ofReal_le_ofReal
  rw [measureReal_def, div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

end Quench
end
