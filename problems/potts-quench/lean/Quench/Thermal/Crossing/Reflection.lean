module

public import Quench.Thermal.Crossing.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Quench.Thermal.Transfer

/-!
# Reflection and reality from the transverse trace
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal

open Complex Metric Set
open scoped Real
open Potts.HarmonicBox

variable {a b r d t B C : ℝ} {z : ℂ} {n : ℕ}

open scoped ComplexConjugate
open MeasureTheory

variable {V : ℝ → ℂ → ℂ} {F : ℕ → ℝ → ℂ → ℂ} {θ : ℝ}

theorem mirror {f : ℂ → ℂ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball 0 r))
    (hp : ∀ t : ℝ, |t| < r → (f (t*I)).im = 0) :
    ∀ z ∈ ball (0:ℂ) r, conj (f (-conj z)) = f z := by
  let g := conj ∘ (fun z : ℂ => f (-z)) ∘ conj
  have hg : DifferentiableOn ℂ g (ball 0 r) := by
    intro w hw
    have hw' : -conj w ∈ ball (0:ℂ) r := by simpa using hw
    exact (differentiableAt_conj_conj_iff.mpr
      (show DifferentiableAt ℂ (fun z : ℂ => f (-z)) (conj w) from
        (hd.differentiableAt (isOpen_ball.mem_nhds hw')).comp (conj w)
          differentiableAt_id.neg)).differentiableWithinAt
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun t : ℝ => (t:ℂ)*I) by fun_prop).tendsto (0:ℝ)
        ).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (ofReal_ne_zero.mpr ht) I_ne_zero
  have he : ∃ᶠ w in 𝓝[≠] (0:ℂ), g w = f w := by
    apply ht.frequently
    have hu : ∀ᶠ t in 𝓝 (0:ℝ), |t| < r := continuous_abs.continuousAt.eventually
      (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < r))
    refine (hu.filter_mono nhdsWithin_le_nhds).frequently.mono fun t hh => ?_
    simpa [g,conj_eq_iff_im] using hp t hh
  have h := (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hd.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) r).isPreconnected
      (mem_ball_self hr) he
  exact fun _ hz => h hz

namespace RotatedTraces

theorem real_near (H : RotatedTraces F V) (hθ : θ ∈ Ioo 0 (2*π)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ioo 0 r, (V θ x).im = 0 := by
  have hs : |π-θ| < π := abs_lt.mpr ⟨by linarith [hθ.2],by linarith [hθ.1]⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hs
  obtain ⟨r,_,hr,hr',_,hd⟩ := H.disk
    (show a ∈ Ioo 0 π from ⟨(abs_nonneg _).trans_lt ha,ha'⟩)
  let d := min r (a-|π-θ|)
  have h₀ : 0 < d := lt_min hr (sub_pos.mpr ha)
  have h₁ : d ≤ r := min_le_left _ _
  have h₂ : d ≤ a-|π-θ| := min_le_right _ _
  have hf : DifferentiableOn ℂ (extended F θ) (ball 0 d) := by
    have h := (hd θ 0 (by simpa using ha.le)).1
    rw [ofReal_zero,zero_mul] at h
    exact h.mono (ball_subset_ball (by linarith))
  have hg := mirror h₀ hf fun t ht => (H.axis (by linarith : |t| + |π-θ| < π)).1
  refine ⟨d,h₀,fun x hx => ?_⟩
  have h := hg (x:ℂ) (by simpa [abs_of_pos hx.1] using hx.2)
  have hx' : x ≤ 1 := hx.2.le.trans (h₁.trans hr')
  have hl := H.agrees_both (θ := θ) (z := -(x:ℂ)) (by simpa using hs)
    (by simpa [abs_of_pos hx.1] using (show x ∈ Set.Ioc 0 1 from ⟨hx.1,hx'⟩))
  have hr'' := H.agrees (θ := θ) (z := (x:ℂ)) (by simpa using hs) ⟨hx.1,hx'⟩
  simpa only [conj_ofReal,hl,neg_re,ofReal_re,ite_eq_right (neg_nonpos.mpr hx.1.le).not_gt,
    neg_neg,hr'',conj_eq_iff_im] using h

theorem represents {τ : Measure Transfer} (H : RotatedTraces F (spatial τ))
    (h : TransferGrowth τ b) : Represents (spatial τ) (fun r θ => (spatial τ θ r).re) := by
  intro θ hθ x hx
  obtain ⟨r,hr,hf⟩ := H.real_near hθ
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => (spatial τ θ t).im) (Ioi 0) :=
    fun t ht => (h.analytic θ (z := (t:ℂ)) ht).im_ofReal
  have hz : (spatial τ θ x).im = 0 :=
    ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      isPreconnected_Ioi (mem_Ioi.mpr (half_pos hr))
        (show (fun t : ℝ => (spatial τ θ t).im) =ᶠ[𝓝 (r/2)] (fun _ => 0) from
          Filter.mem_of_superset (Ioo_mem_nhds (half_pos hr) (half_lt_self hr)) (fun t ht => hf t ht)) hx
  exact Complex.ext rfl (by simpa using hz)

end RotatedTraces

end Quench.Thermal
end
