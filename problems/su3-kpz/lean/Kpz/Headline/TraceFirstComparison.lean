import Kpz.Headline.TraceSplitLimit

/-!
# A first-step estimate from finite momentum bands

The same pair of spatial readings is used at all scales. The three
comparisons of consecutive widths can use independent lattice sizes,
and the comparison of the two spatial windows with the temporal one
is needed at just one width.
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

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {h x M c j : ℝ} {C : Cutoff}

theorem first_comparison (H : Model D F q) (hf : Version D F G)
    (hs : Translated D G C) (ht : TemporalEstimate D G C)
    (J : JointRows hS q (normalizedProbe q) κ) (hc : Regular C d) (hC : Derivatives C)
    (hd : 10^250 ≤ d) (hk : 0 ≤ c) (hj₀ : 0 ≤ j) (hh : 0 < h) (hu : h ≤ 1/(16*(d:ℝ)))
    (hM : 1 ≤ M) (hm : M ≤ 1/h) (hx : x ∈ Icc (0:ℝ) 5)
    (htm : StepBound J C c h M x (-1)) (ha : StepBound J C c h M (x+1/h) 0)
    (hb : StepBound J C c h M (-1/h) 0) (hj : JoinBound J C j h M x) :
    |D.limitNorm x^2 - D.norm h x^2| ≤ 304/M+M*(72*c+4*j+304*10^10)*d*h := by
  let := H.finite
  have hi := hf.isometry H.isometry
  have hJ := J.good_ae H.hermitian H.traceless H.nonzero
  have h₁ := hj.initial hf hi hJ hc hC hd hj₀ hM hm hh hu hx
  have h₂ := gap_step hf hi hJ hc hC hd hk hM hm hh hu hx htm ha hb
  have h₃ := gap_limit H hf hs ht h x
  exact (cost_limit hh (cost_nonneg hk hh hM) h₁ h₂ h₃).trans_eq (by unfold cost; ring)

end Comparison
end Kpz.Headline.Static
