module

public import Kpz.Profile.WaveSquareObservables

/-!
# Analyticity of the expected trace

At a pair of nonzero spectral parameters all four local coordinates
stay bounded in a common neighborhood. Their products have integrable
majorants there, which justify differentiation and evaluation along
the diagonal.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {n : ℕ} {μ : Measure (Table n)} [IsFiniteMeasure μ] {q : ℝ}
  {p : ℂ × ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {f : X → ℂ} {z : X}

lemma Local.neighborhood (h : Local μ) (q : ℝ)
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    ∃ s ∈ 𝓝 z, MatrixBound μ s (fun p => Table.loop q (f p)) ∧
      MatrixBound μ s (fun p => Table.back q (f p)) := by
  let R := ‖near q (f z)‖ + ‖far q (f z)‖ + 1
  have hl : ∀ᶠ p in 𝓝 z, ‖near q (f p)‖ < R :=
    (near_diff q hf).continuousAt.norm.eventually (gt_mem_nhds (by
      unfold R
      linarith [norm_nonneg (far q (f z))]))
  have hr : ∀ᶠ p in 𝓝 z, ‖far q (f p)‖ < R :=
    (far_diff q hf hz).continuousAt.norm.eventually (gt_mem_nhds (by
      unfold R
      linarith [norm_nonneg (near q (f z))]))
  exact ⟨_,hl.and hr,h.both q R (fun _ hp => ⟨hp.1.le,hp.2.le⟩)⟩

lemma Local.majorant (h : Local μ) (q : ℝ) (hp : p ∈ nonzero) :
    ∃ s ∈ 𝓝 p, s ⊆ nonzero ∧ Dominated μ s (Table.observation q) := by
  obtain ⟨s,hs,_,hl⟩ := h.neighborhood q differentiableAt_fst hp.1
  obtain ⟨t,ht,hr,_⟩ := h.neighborhood q differentiableAt_snd hp.2
  have hu : nonzero ∈ 𝓝 p := inter_mem
    (continuous_fst.continuousAt.eventually (eventually_ne_nhds hp.1))
    (continuous_snd.continuousAt.eventually (eventually_ne_nhds hp.2))
  let u := nonzero ∩ (s ∩ t)
  have hl' : MatrixBound μ u (fun p => Table.back q p.1) :=
    fun a b => (hl a b).mono fun _ hp => hp.2.1
  have hr' : MatrixBound μ u (fun p => Table.loop q p.2) :=
    fun a b => (hr a b).mono fun _ hp => hp.2.2
  exact ⟨u,inter_mem hu (inter_mem hs ht),inter_subset_left,(hl'.mul hr').normalized⟩

theorem Local.analytic (h : Local μ) (ha : ∀ᵐ A ∂μ, A.Factorization) (q : ℝ) :
    DifferentiableOn ℂ (kernelMean μ (Table.loop q)) nonzero := by
  have he : kernelMean μ (Table.loop q) =
      (fun p => ∫ A, Table.observation q p A ∂μ) := by
    funext p
    refine integral_congr_ae ?_
    filter_upwards [ha] with A hA
    rw [Table.observation,hA.back]
  rw [he]
  intro p hp
  obtain ⟨s,hs,hu,hb⟩ := h.majorant q hp
  exact (hb.differentiable hs (fun t _ => (Table.observation_continuous _ _).aestronglyMeasurable)
    (ha.mono fun _ hA => (hA.holomorphic q).mono hu)).differentiableWithinAt

lemma diagonal [NeZero n] {ν : Measure (Table n)} [IsProbabilityMeasure ν]
    (ha : ∀ᵐ A ∂ν, A.Factorization) (q : ℝ) (a : ℂ) :
    kernelMean ν (Table.loop q) (a,a) = 1 := by
  suffices kernelMean ν (Table.loop q) (a,a) = ∫ _ : Table n, (1:ℂ) ∂ν by
    simpa using this
  refine integral_congr_ae ?_
  filter_upwards [ha] with A hA
  simp only [normalized,hA.unit,trace_one,Fintype.card_fin]
  exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)

end Kpz.Profile.UniformColour.Certificate.Square.Disk

