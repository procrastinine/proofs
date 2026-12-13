module

public import Quench.Three.Fusion.System

/-!
# Gluing the shifted analytic normalizations

If two analytic functions agree on a vertical line, their germs agree
at each point of the line. The piecewise expression can then be used
without excluding boundary points when differentiating.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

variable {f g : ℂ → ℂ} {b : ℝ} {t : ℂ}

theorem germ_on_line (h : t.re = b) (hf : AnalyticAt ℂ f t) (hg : AnalyticAt ℂ g t)
    (he : ∀ z : ℂ, z.re = b → f z = g z) : f =ᶠ[𝓝 t] g := by
  rcases hf.eventually_eq_or_eventually_ne hg with H | H
  · exact H
  have ht : Tendsto (fun x : ℝ => t + x * Complex.I) (𝓝[>] 0) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨approach t, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [(show 0 < x from hx).ne']
  obtain ⟨x,hx⟩ := (ht.eventually H).exists
  exact False.elim (hx (he _ (by simp [h])))

def cut (b : ℝ) (f g : ℂ → ℂ) (t : ℂ) := if t.re ≤ b then f t else g t

theorem cut_left (h : t.re ≤ b) : cut b f g t = f t := ite_eq_left h

theorem cut_right (h : b ≤ t.re) (he : ∀ z : ℂ, z.re = b → f z = g z) :
    cut b f g t = g t := by
  rcases h.eq_or_lt with h | h
  · exact (cut_left h.symm.le).trans (he t h.symm)
  exact ite_eq_right h.not_ge

theorem analytic_cut (hf : t.re ≤ b → AnalyticAt ℂ f t) (hg : b ≤ t.re → AnalyticAt ℂ g t)
    (he : ∀ z : ℂ, z.re = b → f z = g z) : AnalyticAt ℂ (cut b f g) t := by
  rcases lt_trichotomy t.re b with h | h | h
  · refine (hf h.le).congr ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h)]
      with z hz using (cut_left (le_of_lt hz)).symm
  · refine (hf h.le).congr ?_
    filter_upwards [germ_on_line h (hf h.le) (hg h.ge) he] with z hz
    rw [cut, ← hz, ite_self]
  · refine (hg h.le).congr ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)]
      with z hz using (cut_right (le_of_lt hz) he).symm

theorem differentiable_mirror (h : DifferentiableAt ℂ f (-star t)) :
    DifferentiableAt ℂ (fun z => star (f (-star z))) t := by
  have ht : Tendsto (fun z : ℂ => -star z) (𝓝[≠] t) (𝓝[≠] (-star t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (show ContinuousAt (fun z : ℂ => -star z) t
        by fun_prop)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun e => hz (star_injective (neg_injective e))
  have hd : HasDerivAt (fun z => star (f (-star z))) (-star (deriv f (-star t))) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (((hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).comp ht).star.neg).congr ?_
    intro z
    simp only [Function.comp_apply, slope_def_field, star_div₀, star_sub, star_neg, star_star]
    rw [show -z - -t = -(z-t) by ring, div_neg, neg_neg]
  exact hd.differentiableAt

end Quench.Potts.Three.Spectral
end
