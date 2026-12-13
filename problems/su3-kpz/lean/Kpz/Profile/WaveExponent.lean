import Kpz.Profile.WaveSamplingLaw
import Kpz.Profile.WaveBand

/-!
# The two coordinates of a sampled exponent

For the joint phase and for the compact approximation, a mark law
is tested against the same pair of Green coefficients. Thus there
is a single estimate for the damping in both constructions.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


open Scatter.Cell
open scoped NNReal

variable {C : Cutoff} {B M N U x t : ℝ} {E : Set ℝ}
  {X : Type*} [MeasurableSpace X] {A : Set X} {r : ℝ≥0} {ν : Measure X}
  {i : X → RowIndex d × Bool} {v : X → ℝ}

namespace JointRows

variable (J : JointRows hS q Q κ)

omit [NeZero d] in
lemma weight_eq (C : Cutoff) (M N x t : ℝ) (z : RowIndex d × ℝ) :
    rowWeight C M N x t z.1 z.2 = x*N^2 * density C 0 M z + t*N^3 * density C 1 M z := rfl

lemma combined_integrable (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (N x t : ℝ) (p : ℝ × Ω) :
    Integrable (fun z => rowWeight C M N x t z.1 z.2 * J.phase p z) (rowMeasure d) ∧
    Integrable (fun z => |rowWeight C M N x t z.1 z.2| * J.loss p z) (rowMeasure d) := by
  have hi : Integrable (fun z : RowIndex d × ℝ => rowWeight C M N x t z.1 z.2)
      (rowMeasure d) :=
    ((density_integrable hb hm 0).const_mul (x*N^2)).add
      ((density_integrable hb hm 1).const_mul (t*N^3))
  exact ⟨integrable_weighted_at hi (fun _ => J.measurable_phase.comp measurable_prodMk_left)
      J.phase_bound p,
    integrable_weighted_at hi.abs (fun _ => J.measurable_loss.comp measurable_prodMk_left)
      J.loss_bound p⟩

variable [IsProbabilityMeasure ν]

theorem combined_phase (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v)
    (he : MeasurableSet E)
    (hs : SamplesRows (rowWeight C M N x t) (volume.restrict E) fun f =>
      (r:ℝ) * ∫ z, A.indicator (fun y => f (i y) (v y)) z ∂ν)
    (p : ℝ × Ω) :
    poissonPhase r ν (J.field A i v p) =
      x*N^2 * (∫ z in {z | z.2 ∈ E}, density C 0 M z * J.phase p z ∂rowMeasure d) +
      t*N^3 * (∫ z in {z | z.2 ∈ E}, density C 1 M z * J.phase p z ∂rowMeasure d) := by
  rw [J.sampled_phase ha hi hv he hs p (J.combined_integrable hb hm N x t p).1,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((J.phase_integrable hb hm 0 p).restrict.const_mul (x*N^2))
      ((J.phase_integrable hb hm 1 p).restrict.const_mul (t*N^3))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [weight_eq]
  ring

theorem combined_loss (hb : UniformBounds C d B) (hm : 4 ≤ M) (hn : 0 ≤ N)
    (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v)
    (he : MeasurableSet E)
    (hs : SamplesRows (rowWeight C M N x t) (volume.restrict E) fun f =>
      (r:ℝ) * ∫ z, A.indicator (fun y => f (i y) (v y)) z ∂ν)
    (p : ℝ × Ω) :
    poissonLoss r ν (J.field A i v p) ≤
      |x| * N^2 * J.damping C 0 M p + |t| * N^3 * J.damping C 1 M p := by
  have hg := (J.combined_integrable hb hm N x t p).2
  rw [J.sampled_loss ha hi hv he hs p hg]
  apply (setIntegral_le_integral hg (.of_forall fun z =>
    mul_nonneg (abs_nonneg _) (J.loss_nonneg p z))).trans
  unfold damping Cut.weighted
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((J.loss_integrable hb hm 0 p).const_mul (|x| * N^2))
      ((J.loss_integrable hb hm 1 p).const_mul (|t| * N^3))]
  refine integral_mono hg (((J.loss_integrable hb hm 0 p).const_mul _).add
    ((J.loss_integrable hb hm 1 p).const_mul _)) (fun z => ?_)
  rw [weight_eq]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (J.loss_nonneg _ _)).trans_eq
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hn 2),
    abs_of_nonneg (pow_nonneg hn 3)]
  ring

end JointRows

end Kpz.Profile.Cut
