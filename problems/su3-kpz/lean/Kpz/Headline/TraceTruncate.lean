import Kpz.Headline.TraceAnchor

/-!
# Passing a one-sided estimate with a vanishing exceptional set

The integrand converges almost everywhere along the full scale. The
upper estimates are only needed on an unbounded set of scales, and
may discard a set of arbitrarily small probability. Truncating before
taking the limit avoids any uniform integrability assumption on that set.
-/

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : ℝ → X → ℝ} {g : X → ℝ} {B : ℝ}

private lemma bounded_truncation {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : 0 ≤ M) :
    Integrable (fun x => min (f x) M) μ := by
  refine (integrable_const M).mono' (hf.min measurable_const).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp x) hm)]
  exact min_le_right _ _

theorem transfer_truncated (hf : ∀ N, Measurable (f N)) (hp : ∀ N x, 0 ≤ f N x)
    (hg : Measurable g) (hg' : ∀ x, 0 ≤ g x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun N => f N x) atTop (𝓝 (g x)))
    (hu : ∀ R ε : ℝ, 0 < ε → ∃ (N : ℝ) (_ : R ≤ N) (S : Set X) (E : X → ℝ),
      MeasurableSet S ∧ μ.real S ≤ ε ∧ Integrable E μ ∧ (∀ᵐ x ∂μ, 0 ≤ E x) ∧
      (∫ x, E x ∂μ) ≤ B ∧ (∀ᵐ x ∂μ, x ∉ S → f N x ≤ E x)) :
    Integrable g μ ∧ (∫ x, g x ∂μ) ≤ B := by
  refine Kpz.Profile.Cut.Angle.integral_bound (f := fun n x => min (g x) (n:ℝ))
    hg.aestronglyMeasurable (.of_forall hg') (fun _ => bounded_truncation hg hg' (by positivity))
    (fun _ => .of_forall fun x => le_min (hg' x) (by positivity)) ?_ ?_
  · refine .of_forall fun x => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))] with n hn
    exact le_min le_rfl hn
  intro n
  have hlim : Tendsto (fun N => ∫ x, min (f N x) (n:ℝ) ∂μ) atTop
      (𝓝 (∫ x, min (g x) (n:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (n:ℝ))
      (.of_forall fun N => ((hf N).min measurable_const).aestronglyMeasurable)
      (.of_forall fun N => .of_forall fun x => ?_) (integrable_const _)
      (ht.mono fun x hx => hx.min tendsto_const_nhds)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp N x) (by positivity))]
    exact min_le_right _ _
  by_contra! hc
  let δ := ((∫ x, min (g x) (n:ℝ) ∂μ)-B)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hc)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually
    (lt_mem_nhds (show B+δ < ∫ x, min (g x) (n:ℝ) ∂μ by unfold δ; linarith)))
  obtain ⟨N,hN,S,E,hS,hμ,hi,hn,hb,he⟩ := hu R (δ/((n:ℝ)+1)) (by positivity)
  have hs := (integrable_const (μ := μ) (n:ℝ)).indicator hS
  have ha := integral_mono_ae (bounded_truncation (hf N) (hp N) (μ := μ)
    (show 0 ≤ (n:ℝ) by positivity)) (hi.add hs) (by
      filter_upwards [he,hn] with x hx h₀
      rw [Pi.add_apply]
      by_cases hx' : x ∈ S
      · rw [indicator_of_mem hx']
        exact (min_le_right _ _).trans (le_add_of_nonneg_left h₀)
      rw [indicator_of_notMem hx',add_zero]
      exact (min_le_left _ _).trans (hx hx'))
  simp only [Pi.add_apply] at ha
  rw [integral_add hi hs,integral_indicator hS,setIntegral_const,smul_eq_mul] at ha
  have h₁ := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp hμ
  have h₂ := hR N hN
  change B+δ < ∫ x, min (f N x) (n:ℝ) ∂μ at h₂
  linarith only [ha,hb,h₁,h₂,measureReal_nonneg (μ := μ) (s := S)]

end Kpz.Headline.Static
