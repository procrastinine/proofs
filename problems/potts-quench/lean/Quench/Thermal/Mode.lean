module

public import Quench.Thermal.CellBound

/-!
# Spatial Fourier modes at moving momenta

A common integrable envelope allows removal of compact spatial cutoffs,
including when the momentum and the lattice spacing vary together.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ContDiff

namespace Quench.Thermal

variable {N k : ℕ → ℝ} {κ : ℝ} {G f g F : ℝ → ℝ}

theorem smooth_cosine_window (hi : Integrable G) (hG : ∀ r, 0 ≤ G r)
    (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ r, |f r| ≤ 1) ∧
      (∫ r, G r * |Real.cos (κ*r) - f r|) < ε := by
  choose χ hs hk hb ht using fun n : ℕ => wide_window n
  let f (n : ℕ) (r : ℝ) := Real.cos (κ*r) * χ n r
  have hh (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (show ContDiff ℝ ∞ (fun r => Real.cos (κ*r)) by fun_prop).mul (hs n)
  have hp (n : ℕ) (r : ℝ) : |f n r| ≤ 1 := by
    unfold f
    rw [abs_mul,abs_of_nonneg (hb _ _).1]
    exact (mul_le_of_le_one_left (hb _ _).1 (Real.abs_cos_le_one _)).trans (hb _ _).2
  have hu : Tendsto (fun n => ∫ r, G r * |Real.cos (κ*r) - f n r|) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      hi.aestronglyMeasurable.mul ((by fun_prop : Continuous
        (fun r => |Real.cos (κ*r) - f n r|)).aestronglyMeasurable)) (hi.mul_const 2)
      (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
    · rw [norm_mul,Real.norm_of_nonneg (hG _),Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by linarith [Real.abs_cos_le_one (κ*r),hp n r])) (hG r)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |r|)] with n hn
    simp [f,ht n r hn]
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  exact ⟨f n,hh n,(hk n).mul_left,hp n,hn⟩

theorem mode_distance (hi : Integrable G) (hF : Integrable F)
    (hb : ∀ᵐ r, |F r| ≤ G r) (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ r, |f r| ≤ 1) (hg' : ∀ r, |g r| ≤ 1) :
    dist (∫ r, F r * f r) (∫ r, F r * g r) ≤ ∫ r, G r * |f r - g r| := by
  have hn (r : ℝ) : ‖|f r-g r|‖ ≤ (2:ℝ) := by
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (by linarith [hf' r,hg' r])
  rw [dist_eq_norm,← integral_sub (hF.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf'))
    (hF.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hg'))]
  refine norm_integral_le_of_norm_le (hi.mul_bdd
    (continuous_abs.measurable.comp (hf.sub hg)).aestronglyMeasurable (ae_of_all _ hn)) ?_
  filter_upwards [hb] with r hr
  rw [← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

theorem mode_error (hi : Integrable G) (hG : ∀ r, 0 ≤ G r)
    (hf : Continuous f) (hf' : ∀ r, |f r| ≤ 1)
    (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop (𝓝 κ)) :
    Tendsto (fun i => ∫ r, G r * |Real.cos (k i * sitePoint (N i) r) - f (sitePoint (N i) r)|)
      atTop (𝓝 (∫ r, G r * |Real.cos (κ*r) - f r|)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun i => hi.aestronglyMeasurable.mul
    (((show Continuous (fun x => |Real.cos (k i*x) - f x|) by fun_prop).measurable.comp
      (sitePoint_measurable _)).aestronglyMeasurable)) (hi.mul_const 2)
    (fun i => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (hG _),Real.norm_of_nonneg (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith [Real.abs_cos_le_one (k i*sitePoint (N i) r),hf' (sitePoint (N i) r)])) (hG r)
  have ht := sitePoint_tendsto hN r
  exact tendsto_const_nhds.mul ((Real.continuous_cos.continuousAt.tendsto.comp
    (hk.mul ht)).sub (hf.continuousAt.tendsto.comp ht)).abs

theorem mode_convergence {D : ℕ → ℝ → ℝ} (hi : Integrable G) (hG : ∀ r, 0 ≤ G r)
    (hD : ∀ i, Integrable (D i)) (hd : ∀ i, ∀ᵐ r, |D i r| ≤ G r)
    (hF : Integrable F) (hb : ∀ᵐ r, |F r| ≤ G r)
    (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop (𝓝 κ))
    (ht : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i => ∫ r, D i r * f (sitePoint (N i) r)) atTop (𝓝 (∫ r, F r * f r))) :
    Tendsto (fun i => ∫ r, D i r * Real.cos (k i * sitePoint (N i) r)) atTop
      (𝓝 (∫ r, F r * Real.cos (κ*r))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨f,hs,hc,hf,he⟩ := smooth_cosine_window hi hG κ (by positivity : 0 < ε/3)
  have h₁ := (mode_distance hi hF hb (f := fun r => Real.cos (κ*r))
    (by fun_prop) hs.continuous.measurable (fun _ => Real.abs_cos_le_one _) hf).trans_lt he
  have h₂ := (mode_error hi hG hs.continuous hf hN hk).eventually (gt_mem_nhds he)
  have h₃ := Metric.tendsto_nhds.mp (ht f hs hc) (ε/3) (by positivity)
  filter_upwards [h₂,h₃] with i hi' hh
  have hw := sitePoint_measurable (N i)
  have h₄ := (mode_distance hi (hD i) (hd i)
    (f := fun r => Real.cos (k i * sitePoint (N i) r))
    ((show Continuous (fun r => Real.cos (k i*r)) by fun_prop).measurable.comp hw)
    (hs.continuous.measurable.comp hw) (fun _ => Real.abs_cos_le_one _) (fun _ => hf _)).trans_lt hi'
  exact (dist_triangle4_right _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₄ h₁) hh).trans_eq (by ring))

end Quench.Thermal
end
