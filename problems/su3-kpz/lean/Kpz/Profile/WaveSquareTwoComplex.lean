module

public import Kpz.Profile.WaveSquareEnvelopeAlgebra
public import Kpz.Profile.WaveSquareAnalyticSample
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Two complex parameters in a mean

An integrable majorant on a neighborhood bounds the Fréchet derivative
on a smaller ball by the Schwarz lemma. Its two coordinate derivatives
are almost everywhere limits of measurable difference quotients.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {f : ℂ × ℂ → Ω → ℂ} {s : Set (ℂ × ℂ)} {z : ℂ × ℂ}

private lemma directional (h : s ∈ 𝓝 z)
    (hm : ∀ p ∈ s, AEStronglyMeasurable (f p) μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℂ (fun p => f p ω) z) (v : ℂ × ℂ) :
    AEStronglyMeasurable (fun ω => fderiv ℂ (fun p => f p ω) z v) μ := by
  classical
  let a (t : ℂ) := z + t • v
  let F (t : ℂ) (ω : Ω) := if a t ∈ s then t⁻¹ • (f (a t) ω - f z ω) else (0:ℂ)
  have ha : Continuous a := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : a 0 = z := by simp [a]
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f := F) ?_ ?_
  · intro t
    by_cases ht : a t ∈ s
    · simp only [F,ht,↓reduceIte]
      exact (aestronglyMeasurable_const (b := t⁻¹)).smul ((hm _ ht).sub (hm _ (mem_of_mem_nhds h)))
    · simp only [F,ht,↓reduceIte]
      exact aestronglyMeasurable_const
  filter_upwards [hd] with ω hω
  have ht : HasDerivAt a v 0 := by
    simpa [a] using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add z)
  have hg := (show HasFDerivAt (fun p => f p ω) (fderiv ℂ (fun p => f p ω) z) (a 0)
    by rw [h0]; exact hω.hasFDerivAt).comp_hasDerivAt 0 ht
  refine hg.tendsto_slope.congr' ?_
  have hs : s ∈ 𝓝 (a 0) := h0.symm ▸ h
  filter_upwards [nhdsWithin_le_nhds (ha.continuousAt hs)] with t ht
  change a t ∈ s at ht
  simp only [F,ht,↓reduceIte,slope_def_module,Function.comp_apply,h0,sub_zero]

private lemma measurable_fderiv (h : s ∈ 𝓝 z)
    (hm : ∀ p ∈ s, AEStronglyMeasurable (f p) μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℂ (fun p => f p ω) z) :
    AEStronglyMeasurable (fun ω => fderiv ℂ (fun p => f p ω) z) μ := by
  let a := ContinuousLinearMap.fst ℂ ℂ ℂ
  let b := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hl := (directional h hm hd (1,0)).smul
    (aestronglyMeasurable_const (b := a))
  have hr := (directional h hm hd (0,1)).smul
    (aestronglyMeasurable_const (b := b))
  refine (hl.add hr).congr (.of_forall fun ω => ?_)
  let D := fderiv ℂ (fun p => f p ω) z
  change D (1,0) • a + D (0,1) • b = D
  apply ContinuousLinearMap.ext
  intro p
  change D (1,0) * p.1 + D (0,1) * p.2 = D p
  rw [mul_comm,mul_comm (D (0,1)),← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,
    ← map_add]
  simp

theorem Dominated.differentiable [IsFiniteMeasure μ] (h : Dominated μ s f)
    (hs : s ∈ 𝓝 z) (hm : ∀ p ∈ s, AEStronglyMeasurable (f p) μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableOn ℂ (fun p => f p ω) s) :
    DifferentiableAt ℂ (fun p => ∫ ω, f p ω ∂μ) z := by
  obtain ⟨M,hM,hb⟩ := h.bound
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp hs
  have hz := mem_of_mem_nhds hs
  have hi : Integrable (f z) μ := hM.mono' (hm z hz) (hb.mono fun ω hω => hω z hz)
  let a := r/2
  have ha : 0 < a := half_pos hr
  have hsub : ball z a ⊆ ball z r := ball_subset_ball (half_le_self hr.le)
  apply HasFDerivAt.differentiableAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p ω => fderiv ℂ (fun t => f t ω) p) (ball_mem_nhds z ha)
    (Eventually.mono hs (fun p hp => hm p hp)) hi
    (measurable_fderiv hs hm (hd.mono fun _ hω => hω.differentiableAt hs)) ?_
    ((hM.const_mul 2).div_const a) ?_
  · filter_upwards [hd,hb] with ω hω hw
    intro p hp
    have hin : ball p a ⊆ s := by
      intro t ht'
      apply ht
      rw [mem_ball]
      have h₁ := mem_ball.mp hp
      have h₂ := mem_ball.mp ht'
      unfold a at h₁ h₂
      linarith [dist_triangle t p z]
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hω.mono hin) _ ha
    intro t ht'
    rw [mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw _ (hin ht')) (hw _ (ht (hsub hp))))
  filter_upwards [hd] with ω hω
  intro p hp
  exact (hω.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds (hsub hp)) ht)).hasFDerivAt

end Kpz.Profile.UniformColour.Certificate.Square.Disk
