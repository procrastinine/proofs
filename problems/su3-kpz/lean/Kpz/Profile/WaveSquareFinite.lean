module

public import Kpz.Profile.WaveSquareAnchor

/-!
# A compact family of finite analytic matrices

Continuity in both variables supplies a deterministic envelope on
the closed disk. The radius stays fixed when the number of factors
increases, while the bound can depend on that number.
-/

@[expose] public section

noncomputable section

open Filter Metric Set MeasureTheory Matrix
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}
  {F G : Ω → ℂ → SquareMatrix n}

structure DiskFamily (F : Ω → ℂ → SquareMatrix n) : Prop where
  regular : ∀ ω z, ‖z‖ ≤ 1 → ∀ i j, DifferentiableAt ℂ (fun t => F ω t i j) z
  joint : ∀ ω z, ‖z‖ ≤ 1 → ∀ i j,
    ContinuousAt (fun p : Ω × ℂ => F p.1 p.2 i j) (ω,z)

namespace DiskFamily

theorem one : DiskFamily (fun _ : Ω => fun _ : ℂ => (1 : SquareMatrix n)) :=
  ⟨fun _ _ _ _ _ => differentiableAt_const _,fun _ _ _ _ _ => continuousAt_const⟩

theorem mul (hf : DiskFamily F) (hg : DiskFamily G) :
    DiskFamily (fun ω z => F ω z * G ω z) := by
  constructor
  · intro ω z hz i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ =>
      (hf.regular ω z hz i k).mul (hg.regular ω z hz k j)
  intro ω z hz i j
  simp only [Matrix.mul_apply]
  exact tendsto_finsetSum _ fun k _ => (hf.joint ω z hz i k).mul (hg.joint ω z hz k j)

theorem reflect (hf : DiskFamily F) :
    DiskFamily (fun ω z => F ω (-z)) := by
  constructor
  · intro ω z hz i j
    exact (hf.regular ω (-z) (by rwa [norm_neg]) i j).comp z
      (hasDerivAt_id' z).differentiableAt.neg
  intro ω z hz i j
  exact (hf.joint ω (-z) (by rwa [norm_neg]) i j).comp
    (x := (ω,z)) (f := fun x : Ω × ℂ => (x.1,-x.2)) (continuous_fst.prodMk continuous_snd.neg).continuousAt

lemma entries (hf : DiskFamily F) (ω : Ω) (i j : Fin n) :
    AnalyticAt ℂ (fun z => F ω z i j) 0 := by
  refine DifferentiableOn.analyticAt (s := ball (0:ℂ) 1) ?_ (ball_mem_nhds _ zero_lt_one)
  intro z hz
  exact (hf.regular ω z (by simpa using (mem_ball.mp hz).le) i j).differentiableWithinAt

lemma probe_joint (hf : DiskFamily F) (ω : Ω) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt (fun p : Ω × ℂ => probe F p.2 p.1) (ω,z) := by
  simp only [probe,Square.normalized,Matrix.trace,Matrix.diag_apply]
  apply continuousAt_const.mul
  exact tendsto_finsetSum _ fun i _ => hf.joint ω z hz i i

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

lemma sample (hf : DiskFamily F) : Square.AnalyticSample μ (probe F) 0 1 := by
  have hc (ω : Ω) (z : ℂ) (hz : z ∈ closedBall 0 1) := hf.probe_joint ω (z := z)
    (by simpa using mem_closedBall.mp hz)
  constructor
  · intro z hz
    apply Continuous.aestronglyMeasurable
    rw [continuous_iff_continuousAt]
    intro ω
    exact (hc ω z (ball_subset_closedBall hz)).comp (f := fun a : Ω => (a,z))
      (continuous_id.prodMk continuous_const).continuousAt
  · refine .of_forall fun ω z hz => DifferentiableAt.differentiableWithinAt ?_
    simp only [probe,Square.normalized,Matrix.trace,Matrix.diag_apply]
    exact DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ =>
      hf.regular ω z (by simpa using (mem_ball.mp hz).le) i i) _
  have hu := (isCompact_univ (X := Ω)).prod (isCompact_closedBall (0:ℂ) 1)
  obtain ⟨M,hM⟩ := hu.exists_bound_of_continuousOn
    (f := fun p : Ω × ℂ => probe F p.2 p.1)
    (fun p hp => (hc p.1 p.2 hp.2).continuousWithinAt)
  exact ⟨fun _ => M,integrable_const _,.of_forall fun ω z hz =>
    hM (ω,z) ⟨mem_univ _,ball_subset_closedBall hz⟩⟩

theorem curvature {B : Ω → SquareMatrix n} {R : ℝ} (hf : DiskFamily F)
    (h : MatrixInput μ R B F) (hr : 0 < R) :
    (iteratedDeriv 2 (fun z => ∫ ω, probe F z ω ∂μ) 0).re =
      -(R^2 * ((∫ ω, work (B ω) ∂μ) / n)) :=
  h.curvature hr (.of_forall hf.entries) hf.sample

end DiskFamily

end Kpz.Profile.UniformColour.Certificate.Angular
