import Kpz.Profile.WaveSquareBoards
import Kpz.Profile.WaveSquareCanonical

/-!
# From the finite trace test to the common measurement

The hypotheses concern finite colour count throughout. In particular
the covariance identity is imposed only on the physical cut, through
the incoming finite boards. It is not an input on the analytic process.
-/

noncomputable section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

open Schur Schur.HalfLine Schur.ComplexKernel Angular.RankOne

variable {n : ℕ} [NeZero n] {L u x : ℝ} {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

def MeshLimit (m : Mesh n u x) (L : ℝ) : Prop :=
  ∃ c g, Circle.Process (canonical.K 0) canonical.Z canonical.J n L (side u x) c g ∧
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      TendstoLocallyUniformlyOn (m.test ∘ φ)
        (Circle.anchor (scale u x) (1/4) (g (side u x))) atTop (ball 0 1)

theorem atSquare_of_boards (h : Available D n) (hn : 1 < n) (hu : Geometry u x)
    (hc : ∀ m : Mesh n u x, MeshLimit m L) :
    Circle.AtSquare (canonical.K 0) canonical.Z canonical.J n L u x (Clock.rectangle D u x) := by
  obtain ⟨m,hm⟩ := h hu
  obtain ⟨c,g,hg,φ,hφ,hk⟩ := hc m
  exact ⟨c,g,hg,m.readout hn hu (hg.analytic _ ⟨hu.side_positive.le,le_rfl⟩) hm hφ hk⟩

end Kpz.Profile.UniformColour.Certificate.Square

namespace Kpz.Profile.UniformColour.Certificate

open Schur Schur.ComplexKernel Angular.RankOne

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ m, Cut (S m)}

theorem Square.of_boards
    (h : ∀ {n : ℕ} [NeZero n], Large n → Available (D n) n)
    (hc : ∀ {n : ℕ} [NeZero n] {L u x : ℝ}, Large n → 10^27 ≤ L → L^9 ≤ n →
      Square.Geometry u x → Square.side u x ≤ L → ∀ m : Mesh n u x, Square.MeshLimit m L) :
    Square D measurement := by
  apply Square.of_finite
  intro n L u x hn hL hN hu hx
  have hn' : 1 < n := by
    have hr : (1:ℝ) < n := by linarith only [hn.ten]
    exact_mod_cast hr
  let _ : NeZero n := ⟨(Nat.zero_lt_of_lt hn').ne'⟩
  exact Square.atSquare_of_boards (h hn) hn' hu (hc hn hL hN hu hx)

end Kpz.Profile.UniformColour.Certificate
