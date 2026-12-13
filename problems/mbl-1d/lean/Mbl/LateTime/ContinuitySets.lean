module

public import Mbl.LateTime.Envelope

/-!
# Bounded measurements with a null set of discontinuities

For phase measurements invariant under a common rotation within each
sector, continuous upper and lower bounds suffice. Averaging a bound
over the extra sector rotations preserves its inequality even if the
bound itself has no symmetry.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped Topology

namespace Mbl.LateTime

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (s : ι → κ) (E : ι → ℝ) {B : ℝ}

omit [DecidableEq ι] in
private lemma phase_integrable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] {f : UnitAddTorus ι → V}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) (T : ℝ) :
    IntervalIntegrable (fun t => f (phases E t)) volume 0 T :=
  (intervalIntegrable_const (c := B)).mono_fun
    (hm.comp (phases_continuous E).measurable).aestronglyMeasurable
    (ae_of_all _ fun t => (hb (phases E t)).trans (le_abs_self _))

private lemma majorant_eventually (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℝ} (hi : ShiftInvariant s f) (hm : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ B) (hc : ∀ᵐ x ∂haar ι, ContinuousAt f x)
    {b : ℝ} (hlim : (∫ x, f x ∂haar ι) < b) :
    ∀ᶠ T in atTop, mean (fun t => f (phases E t)) T < b := by
  obtain ⟨g,hg,hfg,hl⟩ := continuous_majorant hb hc hlim
  have hg' := projected_real_mean s E h hg
  filter_upwards [hg'.tendsto.eventually (gt_mem_nhds hl), eventually_gt_atTop (0:ℝ)]
    with T ht hT
  refine lt_of_le_of_lt ?_ ht
  unfold mean
  apply smul_le_smul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on hT.le (phase_integrable E hm hb T)
    (hg'.continuous.intervalIntegrable _ _)
  intro t _
  have hgx : Continuous (fun u => g (shift s (phases E t) u)) :=
    hg.comp ((shift_continuous s).comp (continuous_const.prodMk continuous_id))
  have hle (u) : f (phases E t) ≤ g (shift s (phases E t) u) := by
    rw [← hi (phases E t) u]
    exact hfg _
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const (f (phases E t)))
      (hgx.integrable_of_hasCompactSupport (μ := haar κ) (HasCompactSupport.of_compactSpace _)) hle

theorem independent_real_bounded (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℝ} (hi : ShiftInvariant s f) (hm : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ B) (hc : ∀ᵐ x ∂haar ι, ContinuousAt f x) :
    Tendsto (mean (fun t => f (phases E t))) atTop (𝓝 (∫ x, f x ∂haar ι)) := by
  refine tendsto_order.mpr ⟨?_, fun _ hl => majorant_eventually s E h hi hm hb hc hl⟩
  intro a ha
  have hneg : (∫ x, -f x ∂haar ι) < -a := by rw [integral_neg]; exact neg_lt_neg ha
  have hh := majorant_eventually s E h (f := fun x => -f x)
    (fun x u => congrArg Neg.neg (hi x u)) hm.neg (B := B)
    (fun x => by simpa using hb x) (hc.mono fun _ hx => hx.neg) hneg
  simpa only [mean, intervalIntegral.integral_neg, smul_neg, neg_lt_neg_iff] using hh

theorem independent_bounded (h : IndependentDifferences s E)
    {f : UnitAddTorus ι → ℂ} (hi : ShiftInvariant s f) (hm : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ B) (hc : ∀ᵐ x ∂haar ι, ContinuousAt f x) :
    Tendsto (mean (fun t => f (phases E t))) atTop (𝓝 (∫ x, f x ∂haar ι)) := by
  have hfi : Integrable f (haar ι) :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hh (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
      Tendsto (fun T => L (mean (fun t => f (phases E t)) T)) atTop
        (𝓝 (L (∫ x, f x ∂haar ι))) := by
    have ht := independent_real_bounded s E h (f := fun x => L (f x))
      (fun x u => congrArg L (hi x u)) (L.continuous.measurable.comp hm)
      (fun x => (hL _).trans (hb x))
      (hc.mono fun _ hx => L.continuous.continuousAt.comp hx)
    rw [L.integral_comp_comm hfi] at ht
    refine ht.congr fun T => ?_
    rw [mean, mean, map_smul, L.intervalIntegral_comp_comm (phase_integrable E hm hb T)]
  have hr := hh Complex.reCLM (fun z => by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs] using Complex.abs_re_le_norm z)
  have hj := hh Complex.imCLM (fun z => by
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs] using Complex.abs_im_le_norm z)
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hj).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.re_add_im] using! ht

end Mbl.LateTime
