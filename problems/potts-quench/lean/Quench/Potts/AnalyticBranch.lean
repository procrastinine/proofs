module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Analytic logarithms on convex open sets
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Branch

open Real Set

variable {f g : ℂ → ℂ} {U : Set ℂ} {x : ℂ}

theorem unique (hu : IsPreconnected U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, Complex.exp (f z) = Complex.exp (g z)) (hx : x ∈ U) (h : f x = g x) :
    EqOn f g U :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hu hf hg (fun z hz => Subtype.ext (he z hz)) hx h

theorem analytic (hu : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hg : ContinuousOn g U)
    (he : ∀ z ∈ U, Complex.exp (g z) = f z) : AnalyticOnNhd ℂ g U := by
  intro x hx
  have h₁ : f x / Complex.exp (g x) ∈ Complex.slitPlane := by
    rw [he x hx, div_self (show f x ≠ 0 by rw [← he x hx]; exact Complex.exp_ne_zero _)]
    simp
  have h₂ : AnalyticAt ℂ (fun z => Complex.log (f z / Complex.exp (g x)) + g x) x :=
    (((hf x hx).div analyticAt_const (Complex.exp_ne_zero _)).clog h₁).add analyticAt_const
  refine h₂.congr ?_
  have h₃ : Tendsto (fun z => (g z - g x).im) (𝓝 x) (𝓝 0) := by
    have hh := (hg.continuousAt (hu.mem_nhds hx)).sub (continuousAt_const (y := g x))
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp hh.tendsto
  filter_upwards [hu.mem_nhds hx,h₃ (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)]
    with z hz (h : -π < (g z-g x).im ∧ (g z-g x).im < π)
  simp only [← he z hz,← Complex.exp_sub,Complex.log_exp h.1 h.2.le,sub_add_cancel]

theorem exists_log (hu : IsOpen U) (hc : Convex ℝ U) (hf : AnalyticOnNhd ℂ f U)
    (hn : ∀ z ∈ U, f z ≠ 0) (hx : x ∈ U) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, Complex.exp (g z) = f z) ∧ g x = Complex.log (f x) := by
  have := hc.contractibleSpace ⟨x,hx⟩
  have hs : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨p,hp,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hu
    (hf.continuousOn) (by rintro ⟨z,hz,h⟩;exact hn z hz h)
  change ∀ ⦃z⦄, z ∈ U → Complex.exp (p z) = f z at he
  let g z := p z - p x + Complex.log (f x)
  have hg : ContinuousOn g U := (hp.sub continuousOn_const).add continuousOn_const
  have hm (z) (hz : z ∈ U) : Complex.exp (g z) = f z := by
    dsimp only [g]
    rw [Complex.exp_add, Complex.exp_sub,he hz,he hx,Complex.exp_log (hn x hx),
      div_mul_cancel₀ _ (hn x hx)]
  exact ⟨g,analytic hu hf hg hm,hm,by simp [g]⟩

theorem slit {a : ℂ} (ha : ‖a-1‖ ≤ 1/2) : a ∈ Complex.slitPlane := by
  have h := (Complex.re_le_norm (1-a))
  rw [norm_sub_rev,Complex.sub_re,Complex.one_re] at h
  exact Or.inl (by linarith)

theorem norm {a : ℂ} (ha : ‖a-1‖ ≤ 1/2) : ‖Complex.log a‖ ≤ 3/2 * ‖a-1‖ := by
  simpa only [add_sub_cancel] using Complex.norm_log_one_add_half_le_self ha

end Quench.Potts.Branch
end
