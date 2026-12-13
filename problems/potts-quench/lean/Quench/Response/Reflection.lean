module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
# Reflection of a response transform

A pair of spacelike probes will give an analytic function of a complex scale on the closed
right half-plane away from the origin. Equality of the two boundary readings and strictly
subquadratic growth at zero and infinity force the function to be constant.
-/

open Filter Set Topology
open scoped ComplexConjugate

namespace Quench

noncomputable section

/-- An even function with an isolated singularity and growth strictly below a double pole
extends through the origin. -/
theorem even_extend {f : ℂ → ℂ} (he : ∀ z, f (-z) = f z)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (h0 : Tendsto (fun z => z ^ 2 * f z) (𝓝[≠] 0) (𝓝 0)) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, z ≠ 0 → g z = f z := by
  let h (z : ℂ) := z ^ 2 * f z
  have hzero : h 0 = 0 := by simp [h]
  have hc : ContinuousAt h 0 := by
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hzero]
    exact h0
  have hdiff : Differentiable ℂ h := by
    rw [← differentiableOn_univ,
      ← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (c := (0 : ℂ)) (univ_mem : (univ : Set ℂ) ∈ 𝓝 0)]
    refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, hc⟩
    exact (differentiableAt_id.pow 2).mul (hd z hz.2)
  have hev : (fun z => h (-z)) = h := funext fun z => by simp [h, he]
  have hfirst : dslope h 0 0 = 0 := by
    have hd0 := deriv_comp_neg h 0
    rw [hev, neg_zero] at hd0
    rw [dslope_same]
    linear_combination hd0 / 2
  refine ⟨dslope (dslope h 0) 0,
    fun z => (((hdiff.analyticAt z).dslope 0).dslope 0).differentiableAt, ?_⟩
  intro z hz
  rw [dslope_of_ne _ hz, slope_def_field, hfirst, dslope_of_ne _ hz,
    slope_def_field, hzero, sub_zero, sub_zero, sub_zero]
  dsimp [h]
  field_simp

/-- The only even holomorphic function on the punctured plane with strictly
subquadratic growth at both ends is a constant there. -/
theorem even_rigidity {f : ℂ → ℂ} (he : ∀ z, f (-z) = f z)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (h0 : Tendsto (fun z => z ^ 2 * f z) (𝓝[≠] 0) (𝓝 0))
    (hi : Tendsto (fun z : ℂ => z ^ 2 * f z⁻¹) (𝓝[≠] 0) (𝓝 0))
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : f z = f w := by
  obtain ⟨g, hgd, hge⟩ := even_extend he hd h0
  obtain ⟨k, hkd, hke⟩ := even_extend (f := fun z : ℂ => f z⁻¹)
    (fun t => by rw [inv_neg, he])
    (fun t ht => (hd t⁻¹ (inv_ne_zero ht)).comp t (differentiableAt_id.inv ht)) hi
  have ht : Tendsto g (cocompact ℂ) (𝓝 (k 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine (((hkd 0).continuousAt.tendsto).comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with t ht
    simp only [Function.comp_apply, hke _ (inv_ne_zero ht), inv_inv, hge _ ht]
  rw [← hge _ hz, ← hge _ hw, hgd.apply_eq_of_tendsto_cocompact z ht,
    hgd.apply_eq_of_tendsto_cocompact w ht]

/-- Use the argument in the closed right half-plane. -/
def rightArg (z : ℂ) : ℂ := if 0 ≤ z.re then z else -z

theorem rightArg_re (z : ℂ) : 0 ≤ (rightArg z).re := by
  unfold rightArg
  split
  · assumption
  · rw [Complex.neg_re]
    linarith

@[simp] theorem norm_rightArg (z : ℂ) : ‖rightArg z‖ = ‖z‖ := by
  unfold rightArg
  split <;> simp

theorem rightArg_ne {z : ℂ} (hz : z ≠ 0) : rightArg z ≠ 0 := by
  unfold rightArg
  split <;> simp [hz]

private theorem axis_dense {z : ℂ} (hz : z ≠ 0) (hr : z.re = 0) :
    ∃ᶠ w in 𝓝[≠] z, Complex.re w = 0 ∧ w ≠ 0 := by
  have h : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[≠] 1) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => (t : ℂ) * z) := by fun_prop
      simpa using (hc.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (t : ℂ) * z ≠ z
      simpa [hz] using (show t ≠ 1 from ht)
  apply h.frequently
  apply Eventually.frequently
  filter_upwards [(eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)).filter_mono
    nhdsWithin_le_nhds] with t ht
  simp [Complex.mul_re, hr, hz, ht]

/-- Agreement of opposite imaginary boundary values is enough for holomorphic gluing. -/
theorem reflect_analytic {F : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → AnalyticAt ℂ F z)
    (ha : ∀ z : ℂ, z.re = 0 → z ≠ 0 → F z = F (-z))
    {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (F ∘ rightArg) z := by
  rcases lt_trichotomy 0 z.re with hr | hr | hr
  · apply (hd z hr.le hz).congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds hr)] with w hw
    simp [rightArg, le_of_lt (show 0 < w.re from hw)]
  · have h₁ := hd z hr.le hz
    have h₂ : AnalyticAt ℂ (fun w => F (-w)) z :=
      (hd (-z) (by simp [← hr]) (neg_ne_zero.mpr hz)).comp analyticAt_id.neg
    have h₃ := (h₁.frequently_eq_iff_eventually_eq h₂).mp
      ((axis_dense hz hr.symm).mono fun w hw => ha w hw.1 hw.2)
    apply h₁.congr
    filter_upwards [h₃] with w hw
    simp only [Function.comp_apply, rightArg]
    split
    · rfl
    · exact hw
  · have ha' : AnalyticAt ℂ (fun w => F (-w)) z :=
      (hd (-z) (by simp [hr.le]) (neg_ne_zero.mpr hz)).comp analyticAt_id.neg
    apply ha'.congr
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (gt_mem_nhds hr)] with w hw
    change F (-w) = F (rightArg w)
    simp [rightArg, not_le.mpr (show w.re < 0 from hw)]

/-- A transform analytic near the closed right half-plane except at zero is constant if
opposite imaginary arguments agree and its growth is strictly subquadratic at both ends. -/
theorem reflection_rigidity {F : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → AnalyticAt ℂ F z)
    (ha : ∀ z : ℂ, z.re = 0 → z ≠ 0 → F z = F (-z))
    (h0 : Tendsto (fun z => z ^ 2 * F (rightArg z)) (𝓝[≠] 0) (𝓝 0))
    (hi : Tendsto (fun z : ℂ => z ^ 2 * F (rightArg z⁻¹)) (𝓝[≠] 0) (𝓝 0))
    {z w : ℂ} (zr : 0 ≤ z.re) (wr : 0 ≤ w.re) (hz : z ≠ 0) (hw : w ≠ 0) :
    F z = F w := by
  have he : ∀ t, (F ∘ rightArg) (-t) = (F ∘ rightArg) t := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    simp only [Function.comp_apply, rightArg, Complex.neg_re, neg_neg]
    split_ifs with h k
    · exact (ha t (by linarith) ht).symm
    · rfl
    · rfl
    · linarith
  have h := even_rigidity he (fun _ h => (reflect_analytic hd ha h).differentiableAt)
    h0 hi hz hw
  simpa [rightArg, zr, wr] using h

end
end Quench
