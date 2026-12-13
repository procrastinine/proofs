module

public import Kpz.Profile.WaveAbelRadial

/-!
# Local mass from the real part of the resolvent

At radial distance δ from the unit circle, the real part of the
Cauchy kernel is nonnegative and is at least 1/(4δ) on a chordal
neighbourhood of size δ. This estimate on short intervals avoids
a pointwise boundary convergence assumption.
-/
@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Abel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a : X → ℝ} {g : X → ℂ} {z : ℂ} {ρ B : ℝ}

variable {ξ : ℂ} {δ : ℝ}

lemma radial_lower (_hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : ‖z‖ ≤ 1) :
    δ ≤ (1-((1-δ:ℝ):ℂ)*z).re := by
  rw [sub_re,one_re,re_ofReal_mul]
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hδ') ((re_le_norm z).trans hz)]

lemma radial_upper (hδ : 0 < δ) (hδ' : δ ≤ 1) (hz : ‖z‖ ≤ 1) (he : ‖1-z‖ ≤ δ) :
    1 ≤ 4*δ * ((1-((1-δ:ℝ):ℂ)*z)⁻¹).re := by
  have hr := radial_lower hδ hδ' hz
  have hp := hδ.trans_le (hr.trans (re_le_norm _))
  have hb : ‖1-((1-δ:ℝ):ℂ)*z‖ ≤ 2*δ := by
    have h : 1-((1-δ:ℝ):ℂ)*z = 1-z+(δ:ℂ)*z := by push_cast; ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_real,Real.norm_of_nonneg hδ.le]
    linarith [mul_le_of_le_one_right hδ.le hz]
  rw [inv_re,normSq_eq_norm_sq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hb,mul_le_mul_of_nonneg_left hr hδ.le]

theorem mass_of_transform (ha : Integrable a μ) (hp : ∀ x, 0 ≤ a x)
    (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hξ : ‖ξ‖ = 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : ‖transform μ a g (((1-δ:ℝ):ℂ)*ξ)‖ ≤ B)
    {s : Set X} (hs : MeasurableSet s) (hc : ∀ x ∈ s, ‖1-ξ*g x‖ ≤ δ) :
    (∫ x in s, a x ∂μ) ≤ 4*δ*B := by
  let w := ((1-δ:ℝ):ℂ)
  let f (x : X) := (1-w*(ξ*g x))⁻¹ * (a x:ℂ)
  have hu (x : X) : ‖ξ*g x‖ ≤ 1 := by rw [norm_mul,hξ,one_mul]; exact hg _
  have h₀ (x : X) : δ ≤ (1-w*(ξ*g x)).re := radial_lower hδ hδ' (hu x)
  have hi : Integrable f μ := by
    have hm' : Measurable (fun x => (1-w*(ξ*g x))⁻¹) := by fun_prop
    apply (ha.norm.const_mul δ⁻¹).mono'
      (hm'.aestronglyMeasurable.mul (ha.ofReal (𝕜 := ℂ)).aestronglyMeasurable)
    refine ae_of_all _ fun x => ?_
    change ‖(1-w*(ξ*g x))⁻¹ * (a x:ℂ)‖ ≤ δ⁻¹ * ‖a x‖
    rw [norm_mul,norm_inv,norm_real]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_div] using one_div_le_one_div_of_le hδ ((h₀ x).trans (re_le_norm _)))
      (norm_nonneg _)
  have he : (∫ x, (f x).re ∂μ) = (transform μ a g (w*ξ)).re := by
    unfold transform
    simp_rw [mul_assoc w]
    exact integral_re hi
  have hn (x : X) : 0 ≤ (f x).re := by
    dsimp only [f]
    rw [re_mul_ofReal,inv_re]
    exact mul_nonneg (div_nonneg (hδ.le.trans (h₀ _)) (normSq_nonneg _)) (hp x)
  have h1 : (∫ x in s, a x ∂μ) ≤ ∫ x in s, 4*δ*(f x).re ∂μ := by
    apply integral_mono_ae ha.integrableOn (hi.re.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem hs] with x hx
    change a x ≤ 4*δ*(f x).re
    unfold f
    rw [re_mul_ofReal,← mul_assoc]
    exact le_mul_of_one_le_left (hp _) (radial_upper hδ hδ' (hu x) (hc x hx))
  have h2 : (∫ x, (f x).re ∂μ) ≤ B := he.trans_le ((re_le_norm _).trans hb)
  rw [integral_const_mul] at h1
  have h3 : (∫ x in s, (f x).re ∂μ) ≤ ∫ x, (f x).re ∂μ :=
    setIntegral_le_integral hi.re (ae_of_all _ hn)
  exact h1.trans (mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity))

theorem mass_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (ha : Integrable a μ) (hp : ∀ x, 0 ≤ a x)
    (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hb : ∀ n, ‖moments μ a (mean g) n‖ ≤ B/(1+ρ)^n)
    (hξ : ‖ξ‖ = 1) (hk : ‖1-ξ‖^2 ≤ ρ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s : Set X} (hs : MeasurableSet s) (hc : ∀ x ∈ s, ‖1-ξ*g x‖ ≤ δ) :
    (∫ x in s, a x ∂μ) ≤ 16*δ*B/ρ := by
  have hb' := transform_bound hρ hρ' ha hm hg hb hξ hk
    (sub_nonneg.mpr hδ') (by linarith)
  exact (mass_of_transform ha hp hm hg hξ hδ hδ' hb' hs hc).trans_eq (by ring)

end Kpz.Profile.Cut.Abel
