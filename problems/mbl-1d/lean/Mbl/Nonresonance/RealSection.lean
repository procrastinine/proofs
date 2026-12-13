module

public import Mbl.Nonresonance.AnalyticNull
public import Mathlib.Analysis.Complex.Basic

/-!
# Real zeros of holomorphic functions of the fields

An identity on a real neighborhood gives one on a complex
neighborhood. This lets us use continuations around branch points
even if the random law is supported on real fields of Lebesgue
measure zero.
-/

@[expose] public section
noncomputable section

namespace Mbl.Nonresonance

open Finset


open Filter Function MeasureTheory Set Mbl.Probability Metric
open scoped Topology ENNReal

/-- The real slice of a finite complex field space. -/
def realFields {I : Type*} [Fintype I] : (I → ℝ) →L[ℝ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

variable {I : Type*} [Fintype I] {F : (I → ℂ) → ℂ} {x : I → ℝ}
    {S : Set (I → ℂ)} {r : ℝ}

@[simp] lemma realFields_apply (y : I → ℝ) (i : I) : realFields y i = (y i : ℂ) := rfl

private lemma line_zero {G : ℂ → ℂ} {a : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ G (closedBall (a : ℂ) r))
    (hz : ∀ u : ℝ, (u : ℂ) ∈ closedBall (a : ℂ) r → G u = 0) :
    EqOn G 0 (closedBall (a : ℂ) r) := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hn => by simpa using hn)
  refine ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall _ _).isPreconnected (mem_closedBall_self hr.le) (ht.frequently ?_)
  apply Eventually.frequently
  filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr))]
    with t hm
  exact hz t hm

private lemma complex_update [DecidableEq I] (z : I → ℂ) (i : I) (u : ℂ) :
    AnalyticAt ℂ (fun a : ℂ => update z i a) u := by
  have hf : (fun a : ℂ => update z i a) =
      fun a : ℂ => update z i 0 + a • (Pi.single i (1 : ℂ) : I → ℂ) := by
    funext a j
    by_cases hj : j = i
    · simp [hj]
    simp [hj]
  rw [hf]
  exact analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)

private lemma real_to_complex (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ F (closedBall (realFields x) r))
    (hz : ∀ y ∈ closedBall (realFields x) r,
      (∀ i, ∃ t : ℝ, y i = (t : ℂ)) → F y = 0)
    (T : Finset I) (y : I → ℂ) (hy : y ∈ closedBall (realFields x) r)
    (hc : ∀ i ∉ T, ∃ t : ℝ, y i = (t : ℂ)) : F y = 0 := by
  classical
  induction T using Finset.induction_on generalizing y with
  | empty => exact hz _ hy fun i => hc i (notMem_empty i)
  | @insert i T hi ih =>
    have hys := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp hy)
    have hmem (t : ℂ) (ht : t ∈ closedBall (x i : ℂ) r) :
        update y i t ∈ closedBall (realFields x) r := by
      rw [mem_closedBall, dist_pi_le_iff hr.le]
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [update_self, realFields_apply] using mem_closedBall.mp ht
      simpa only [update_of_ne hj] using hys j
    have hg : AnalyticOnNhd ℂ (fun t => F (update y i t)) (closedBall (x i : ℂ) r) :=
      fun t ht => (ha _ (hmem t ht)).comp (complex_update y i t)
    have hline : ∀ u : ℝ, (u : ℂ) ∈ closedBall (x i : ℂ) r → F (update y i (u : ℂ)) = 0 := by
      intro u hu
      apply ih _ (hmem _ hu)
      intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨u, update_self _ _ _⟩
      rw [update_of_ne he]
      exact hc j (by simp [he, hj])
    simpa using line_zero hr hg hline (show y i ∈ closedBall (x i : ℂ) r from hys i)

/-- A holomorphic function which vanishes on a real neighborhood
vanishes throughout the connected region of analyticity. -/
theorem real_identity (hs : IsOpen S) (hp : IsPreconnected S)
    (ha : AnalyticOnNhd ℂ F S) (hx : realFields x ∈ S)
    (h0 : F ∘ realFields =ᶠ[𝓝 x] 0) : EqOn F 0 S := by
  have ht : Tendsto (fun v : I → ℂ => fun i => (v i).re) (𝓝 (realFields x)) (𝓝 x) := by
    have ht : Continuous (fun v : I → ℂ => fun i => (v i).re) := by fun_prop
    simpa only [realFields_apply, Complex.ofReal_re] using ht.tendsto (realFields x)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hs.mem_nhds hx) (ht.eventually h0))
  have hsub : closedBall (realFields x) r ⊆ S := fun _ hy => (hball hy).1
  have hz : ∀ y ∈ closedBall (realFields x) r,
      (∀ i, ∃ t : ℝ, y i = (t : ℂ)) → F y = 0 := by
    intro y hy h
    have he : realFields (fun i => (y i).re) = y := by
      funext i
      obtain ⟨u, hu⟩ := h i
      simp [hu]
    have h1 : F (realFields (fun i => (y i).re)) = 0 := (hball hy).2
    rwa [he] at h1
  apply ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hp hx
  filter_upwards [closedBall_mem_nhds (realFields x) hr] with y hy
  exact real_to_complex hr (ha.mono hsub) hz univ y hy (by simp)

/-- A zero of a holomorphic function sampled at real fields forces
an identity throughout the chart almost surely. -/
theorem holomorphic_identity [DecidableEq I] {μ : Measure (I → ℝ)}
    [IsProbabilityMeasure μ] {q : ℝ → ℝ≥0∞} (hs : IsOpen S) (hp : IsPreconnected S)
    (ha : AnalyticOnNhd ℂ F S) (hμ : ∀ i, ConditionalBound μ i q) (hq : q 0 = 0) :
    ∀ᵐ x ∂μ, realFields x ∈ S → F (realFields x) = 0 → EqOn F 0 S := by
  have h : AnalyticOnNhd ℝ (F ∘ realFields) (realFields ⁻¹' S) :=
    fun y hy => ((ha _ hy).restrictScalars (𝕜 := ℝ)).comp (realFields.analyticAt y)
  filter_upwards [analytic_identity (hs.preimage realFields.continuous) h hμ hq] with y hy hys h0
  exact real_identity hs hp ha hys (hy hys h0)

end Mbl.Nonresonance
