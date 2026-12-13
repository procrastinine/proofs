import Kpz.Headline.TraceMomentumPrice

/-!
# Phase estimates used in the first comparison of time and space

At a fixed rapidity displacement, compare successive widths of a single
window. The second estimate is needed only at the initial scale, where
two spatial windows approximate one window involving time.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation Kpz.Transport

def read (J : JointRows hS q Q κ) (C : Cutoff) (N ε x t b : ℝ) (p : ℝ × Y) :=
  x*N^2*displacedBand J C 0 (ε*N) (N*b) p + t*N^3*displacedBand J C 1 (ε*N) (N*b) p

def rate (d : ℕ) (c h e : ℝ) :=
  c*d*e*(h/e)^(1/4:ℝ)

def StepBound (J : JointRows hS q Q κ) (C : Cutoff) (c h M x t : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → 2*e ≤ h → ∃ N : ℝ, (2*d/e)^80000 ≤ N ∧
    PhaseBound κ N (M*(h/e)^(1/4:ℝ)) (rate d c h e)
      (read J C N (2*e) x t 0) (read J C N e x t 0) (e^16)

def JoinBound (J : JointRows hS q Q κ) (C : Cutoff) (c h M x : ℝ) : Prop :=
  ∃ N : ℝ, (2*d/h)^80000 ≤ N ∧ PhaseBound κ N M (c*d*h)
    (read J C N h (x+1/h) 0 0 + read J C N h (-1/h) 0 h) (read J C N h x (-1) 0) (h^16)

end Comparison
end Kpz.Headline.Static
