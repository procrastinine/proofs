module

public import Quench.Response.Pointwise

/-!
# Recovering time tests from sharp endpoints

The commutator sees the odd part of a spectral measure. To compare
two of them we move the negative terms to the opposite side of the
equality. Integration by parts converts endpoints to arbitrary smooth
time packets using a single window for their whole support.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace Quench

def halfProbe (χ : ℝ → ℝ) (κ s : ℝ) (q : Lab) :=
  packet χ (q.1-κ) * sharp (-q.2) s

variable {χ f g : ℝ → ℝ} {μ σ : Measure Lab}

theorem reflected_window (hi : Integrable windowWeight μ) :
    Integrable windowWeight (μ.map Neg.neg) := by
  rw [integrable_map_measure windowWeight_positive.continuous.aestronglyMeasurable
    measurable_neg.aemeasurable]
  refine hi.congr (ae_of_all _ fun q => ?_)
  simp [windowWeight,spaceWeight,softWeight]

theorem halfProbe_continuous (hc : Continuous χ) (hk : HasCompactSupport χ) (κ : ℝ) :
    Continuous (Function.uncurry (halfProbe χ κ)) :=
  ((packet_continuous hc hk).comp (show Continuous (fun z : ℝ × Lab => z.2.1-κ)
    by fun_prop)).mul (sharp_continuous.comp
      (show Continuous (fun z : ℝ × Lab => (-z.2.2,z.1)) by fun_prop))

theorem translated_packet {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p)
    (κ p : ℝ) : ‖packet χ (p-κ)‖ ≤ C * (1+|κ|)^2 * softWeight p := by
  rw [mul_assoc]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (translated_softWeight p κ) hC)

theorem halfProbe_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p)
    (κ s : ℝ) (q : Lab) :
    ‖halfProbe χ κ s q‖ ≤ C * (1+|κ|)^2 * (2+|s|) * windowWeight q := by
  rw [halfProbe, norm_mul]
  have hp := translated_packet hC hb κ q.1
  refine (mul_le_mul hp (sharp_decay (-q.2) s) (norm_nonneg _)
    ((norm_nonneg _).trans hp)).trans_eq ?_
  rw [abs_neg,windowWeight,spaceWeight]
  ring

theorem halfProbe_integrable (hi : Integrable windowWeight μ)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (κ s : ℝ) :
    Integrable (halfProbe χ κ s) μ := by
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  have hc : Continuous (halfProbe χ κ s) := (halfProbe_continuous hs.continuous hk κ).comp
    (continuous_const.prodMk continuous_id)
  exact (hi.const_mul _).mono' hc.aestronglyMeasurable
    (ae_of_all _ (halfProbe_bound hC hb κ s))

theorem endpoint_split (hi : Integrable windowWeight μ)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) (κ s : ℝ) :
    endpoint μ χ (κ,s) = I * ((∫ q, halfProbe χ κ s q ∂μ) -
      ∫ q, halfProbe χ κ s q ∂μ.map Neg.neg) := by
  have hc : Continuous (halfProbe χ κ s) := (halfProbe_continuous hs.continuous hk κ).comp
    (continuous_const.prodMk continuous_id)
  have hj := halfProbe_integrable (reflected_window hi) hs hk κ s
  rw [integrable_map_measure hc.aestronglyMeasurable measurable_neg.aemeasurable] at hj
  change Integrable (fun q => halfProbe χ κ s (-q)) μ at hj
  rw [endpoint,integral_map measurable_neg.aemeasurable hc.aestronglyMeasurable,
    ← integral_sub (halfProbe_integrable hi hs hk κ s) hj,← integral_const_mul]
  simp only [halfProbe,endpointProbe,Prod.fst_neg,Prod.snd_neg,neg_neg]

theorem halfProbe_cross (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) {κ s : ℝ}
    (he : endpoint μ χ (κ,s) = endpoint σ χ (κ,s)) :
    (∫ q, halfProbe χ κ s q ∂(μ+σ.map Neg.neg)) =
      ∫ q, halfProbe χ κ s q ∂(σ+μ.map Neg.neg) := by
  rw [endpoint_split hi hs hk,endpoint_split hj hs hk] at he
  have h := mul_left_cancel₀ I_ne_zero he
  rw [integral_add_measure (halfProbe_integrable hi hs hk κ s)
    (halfProbe_integrable (reflected_window hj) hs hk κ s),
    integral_add_measure (halfProbe_integrable hj hs hk κ s)
    (halfProbe_integrable (reflected_window hi) hs hk κ s)]
  linear_combination h

theorem sharp_derivative (u s : ℝ) : HasDerivAt (sharp u) (wave u s) s :=
  intervalIntegral.integral_hasDerivAt_right ((wave_continuous u).intervalIntegrable _ _)
    ((wave_continuous u).stronglyMeasurableAtFilter _ _) (wave_continuous u).continuousAt

theorem sharp_integral (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (u : ℝ) :
    (∫ s, sharp u s * ((deriv g s:ℝ) : ℂ)) = -packet g u := by
  let v := fun t => (g t:ℂ)
  let v' := fun t => ((deriv g t:ℝ):ℂ)
  have hv : ∀ s ∈ tsupport (sharp u), HasDerivAt v (v' s) s :=
    fun s _ => ((contDiff_infty_iff_deriv.mp hg).1 s).hasDerivAt.ofReal_comp
  have hvk : HasCompactSupport v := hl.comp_left (g := Complex.ofReal) ofReal_zero
  have hvk' : HasCompactSupport v' := hl.deriv.comp_left (g := Complex.ofReal) ofReal_zero
  have hd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have hu : Continuous (sharp u) := sharp_continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (sharp u * v') volume :=
    (hu.mul (continuous_ofReal.comp hd)).integrable_of_hasCompactSupport hvk'.mul_left
  have hj : Integrable (wave u * v) volume :=
    ((wave_continuous u).mul (continuous_ofReal.comp hg.continuous)).integrable_of_hasCompactSupport
      hvk.mul_left
  have hc : HasCompactSupport (sharp u * v) := hvk.mul_left
  have he := integral_mul_deriv_eq_deriv_mul (fun s _ => sharp_derivative u s) hv hi hj
    (hc.is_zero_at_infty.mono_left atBot_le_cocompact)
    (hc.is_zero_at_infty.mono_left atTop_le_cocompact)
  simpa only [sub_zero,zero_sub,packet,v',v] using he

theorem halfProbe_time (hi : Integrable windowWeight μ)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (κ : ℝ) :
    (∫ s, (∫ q, halfProbe χ κ s q ∂μ) * ((deriv g s:ℝ) : ℂ)) =
      -(∫ q, packet χ (q.1-κ) * packet g (-q.2) ∂μ) := by
  have := windowWeight_positive.finiteOnCompacts hi
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  let a (s : ℝ) := C * (1+|κ|)^2 * (2+|s|) * ‖deriv g s‖
  have hd := (contDiff_infty_iff_deriv.mp hg).2.continuous
  have ha : Integrable a volume := (show Continuous a by unfold a;fun_prop).integrable_of_hasCompactSupport
    (hl.deriv.norm.mul_left)
  let F (s : ℝ) (q : Lab) := halfProbe χ κ s q * ((deriv g s:ℝ) : ℂ)
  have hc : Continuous (Function.uncurry F) := (halfProbe_continuous hs.continuous hk κ).mul
    (continuous_ofReal.comp (hd.comp continuous_fst))
  have hj : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (ha.mul_prod hi).mono' hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,F,norm_mul,norm_real,a]
    exact (mul_le_mul_of_nonneg_right (halfProbe_bound hC hb κ z.1 z.2)
      (norm_nonneg _)).trans_eq (by ring)
  have he := integral_integral_swap hj
  simp only [F,integral_mul_const] at he
  rw [he]
  simp only [halfProbe,mul_assoc,integral_const_mul,sharp_integral hg hl,mul_neg,integral_neg]

theorem SameWindows.time (h : SameWindows μ σ)
    (hi : Integrable windowWeight μ) (hj : Integrable windowWeight σ)
    (hg : ContDiff ℝ ∞ g) (hl : HasCompactSupport g) (M : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ X, |X| ≤ M → χ X = 1) ∧
      ∀ κ : ℝ, (∫ q, packet χ (q.1-κ) * packet g (-q.2) ∂(μ+σ.map Neg.neg)) =
        ∫ q, packet χ (q.1-κ) * packet g (-q.2) ∂(σ+μ.map Neg.neg) := by
  obtain ⟨U,hU⟩ := hl.deriv.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport (deriv g)))
  obtain ⟨χ,hs,hk,hm,he⟩ := h |U| M (abs_nonneg _)
  refine ⟨χ,hs,hk,hm,fun κ => ?_⟩
  apply neg_injective
  rw [← halfProbe_time (hi.add_measure (reflected_window hj)) hs hk hg hl,
    ← halfProbe_time (hj.add_measure (reflected_window hi)) hs hk hg hl]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  by_cases ht : s ∈ tsupport (deriv g)
  · simp only [halfProbe_cross hi hj hs hk (he κ s ((hU s ht).trans (le_abs_self _)))]
  · simp [image_eq_zero_of_notMem_tsupport ht]

end Quench
end
