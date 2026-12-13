import Kpz.Profile.WaveSigned
import Kpz.Profile.WaveDensity
import Kpz.Profile.WavePointwise

/-!
# Reading the Green averages from the marked Poisson law

The imaginary exponent has the signed density. In the real exponent
one keeps the absolute density, so the loss is nonnegative. These
identities apply to the full rapidity line and to its finite cutoffs.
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

omit [NeZero d] in
lemma row_integral_region {g : RowIndex d × ℝ → ℝ} (he : MeasurableSet E)
    (hi : Integrable g (rowMeasure d)) :
    (∫ z in {z | z.2 ∈ E}, g z ∂rowMeasure d) =
      ∑' j, ∫ u in E, g (j,u) := by
  have he' : MeasurableSet {z : RowIndex d × ℝ | z.2 ∈ E} := measurable_snd he
  rw [← integral_indicator he',row_integral (hi.indicator he')]
  refine tsum_congr (fun j => ?_)
  rw [← integral_indicator he]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases h : u ∈ E <;> simp [h]

namespace JointRows

variable (J : JointRows hS q Q κ)

lemma signed_phase_test (w : RowIndex d → ℝ → ℝ) (p : ℝ × Ω)
    (i : RowIndex d) (u : ℝ) :
    signedTest w (fun j v => (J.signed p j v).im) i u = w i u * J.phase p (i,u) := by
  by_cases h : 0 ≤ w i u
  · simp [signedTest,signed,phase,h,abs_of_nonneg h]
  · simp [signedTest,signed,phase,h,abs_of_neg (lt_of_not_ge h)]

lemma signed_loss_test (w : RowIndex d → ℝ → ℝ) (p : ℝ × Ω)
    (i : RowIndex d) (u : ℝ) :
    signedTest w (fun j v => 1 - (J.signed p j v).re) i u =
      |w i u| * J.loss p (i,u) := by
  by_cases h : 0 ≤ w i u <;> simp [signedTest,signed,loss,h]

lemma signed_at (p : ℝ × Ω) :
    Measurable (fun z : (RowIndex d × Bool) × ℝ => J.signed p z.1 z.2) :=
  J.signed_measurable.comp ((measurable_const (a := p)).prodMk measurable_id)

variable [IsProbabilityMeasure ν] {w : RowIndex d → ℝ → ℝ}

theorem sampled_phase (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v)
    (he : MeasurableSet E)
    (hs : SamplesRows w (volume.restrict E) fun f =>
      (r:ℝ) * ∫ z, A.indicator (fun y => f (i y) (v y)) z ∂ν)
    (p : ℝ × Ω)
    (hg : Integrable (fun z => w z.1 z.2 * J.phase p z) (rowMeasure d)) :
    poissonPhase r ν (J.field A i v p) =
      ∫ z in {z | z.2 ∈ E}, w z.1 z.2 * J.phase p z ∂rowMeasure d := by
  have hf := hs (fun j v => (J.signed p j v).im) (J.signed_at p).im
    ⟨1,fun j v => (Complex.abs_im_le_norm _).trans_eq (J.signed_unit p j v)⟩
  rw [J.field_phase ha hi hv,row_integral_region he hg]
  refine hf.2.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  exact integral_congr_ae (.of_forall fun u => J.signed_phase_test w p j u)

theorem sampled_loss (ha : MeasurableSet A) (hi : Measurable i) (hv : Measurable v)
    (he : MeasurableSet E)
    (hs : SamplesRows w (volume.restrict E) fun f =>
      (r:ℝ) * ∫ z, A.indicator (fun y => f (i y) (v y)) z ∂ν)
    (p : ℝ × Ω)
    (hg : Integrable (fun z => |w z.1 z.2| * J.loss p z) (rowMeasure d)) :
    poissonLoss r ν (J.field A i v p) =
      ∫ z in {z | z.2 ∈ E}, |w z.1 z.2| * J.loss p z ∂rowMeasure d := by
  have ht (j v) : |1 - (J.signed p j v).re| ≤ 2 := by
    have h := (Complex.abs_re_le_norm _).trans_eq (J.signed_unit p j v)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h]
  have hf := hs (fun j v => 1 - (J.signed p j v).re)
    (measurable_const.sub (J.signed_at p).re) ⟨2,ht⟩
  rw [J.field_loss ha hi hv,row_integral_region he hg]
  refine hf.2.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  exact integral_congr_ae (.of_forall fun u => J.signed_loss_test w p j u)

end JointRows

end Kpz.Profile.Cut
