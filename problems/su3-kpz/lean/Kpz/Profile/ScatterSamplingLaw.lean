import Kpz.Profile.ScatterCoupling
import Kpz.Profile.ScatterUniformCells
import Kpz.Profile.WaveCutoff

/-!
# Test functions for the signed quantum row measure

One formula handles momentum, frequency, and any real linear
combination of them. The sign determines the choice of a forward or
adjoint row, while the absolute value gives the sampling rate. For
the compact approximation we use the frequency alone and restrict
the rapidity integral.
-/

noncomputable section

open Matrix MeasureTheory Set
open scoped NNReal

namespace Kpz.Profile.Scatter

variable {d : ℕ}

namespace Cell

def rowWeight (K : Cutoff) (M N x t : ℝ) (i : RowIndex d) (u : ℝ) :=
  x * N ^ 2 * widthWeight K d (i.1.val + 1) 0 M (i.2 + 1) u +
  t * N ^ 3 * widthWeight K d (i.1.val + 1) 1 M (i.2 + 1) u

def signedTest (w : RowIndex d → ℝ → ℝ) (f : RowIndex d × Bool → ℝ → ℝ)
    (i : RowIndex d) (u : ℝ) :=
  |w i u| * f (i, decide (0 ≤ w i u)) u

def SamplesRows (w : RowIndex d → ℝ → ℝ) (μ : Measure ℝ)
    (I : (RowIndex d × Bool → ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : RowIndex d × Bool → ℝ → ℝ, Measurable (Function.uncurry f) →
    (∃ L : ℝ, ∀ i u, |f i u| ≤ L) →
    (∀ i, Integrable (signedTest w f i) μ) ∧
    HasSum (fun i => ∫ u, signedTest w f i u ∂μ) (I f)

end Cell

variable {X : Type*} [MeasurableSpace X] [NeZero d] {Q : Matrix (Fin d) (Fin d) ℂ}
  {Ψ : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {C N ε R x t α A : ℝ}

open Classical in
def CoupledDistribution.Samples (w : CoupledDistribution X Q Ψ m C N ε R x t) (K : Cell.Cutoff) :=
  Cell.SamplesRows (Cell.rowWeight (d := d) K (ε * N) N x t) volume fun f =>
    (w.r : ℝ) * ∫ z, w.A.indicator (fun y => f (w.idx y) (N * (w.l y).v)) z ∂(w.ν : Measure X)

omit [NeZero d] in
def SamplesFrequency (w : SignedDistribution X d α A N) (K : Cell.Cutoff) :=
  Cell.SamplesRows (Cell.rowWeight (d := d) K (N ^ (1 - α)) N 0 1)
    (volume.restrict (Icc (-(N ^ (1 - α/3))) (N ^ (1 - α/3)))) fun f =>
      (w.r : ℝ) * ∫ z, f (w.i z) (w.v z) ∂(w.ν : Measure X)

end Kpz.Profile.Scatter
