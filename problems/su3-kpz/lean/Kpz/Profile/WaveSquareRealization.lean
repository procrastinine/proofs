import Kpz.Profile.WaveSquarePhysicalProcess
import Kpz.Profile.WaveSquareFromBoards

/-!
# A physical rectangle is determined by its finite board measurements
-/

noncomputable section

open Filter

namespace Kpz.Profile.UniformColour.Certificate

open Schur Schur.HalfLine Schur.ComplexKernel Angular.RankOne
variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)}

theorem Square.of_available (h : ∀ {n : ℕ} [NeZero n], Large n → Available (D n) n) :
    Square D measurement := by
  apply Square.of_boards h
  intro n _ L u x hn _ _ hu _ m
  have hp : Square.Circle.Process (canonical.K 0) canonical.Z canonical.J n L (Square.side u x)
      (Physical.regular n) (Physical.kernel n) :=
    Physical.physical_process n (initial_mode (Picard.coefficient Picard.solution))
      (shift_mode Picard.flow) reversal_mode L (Square.side u x)
  exact ⟨_,_,hp,id,tendsto_id,Physical.resolution m hu⟩

end Kpz.Profile.UniformColour.Certificate
