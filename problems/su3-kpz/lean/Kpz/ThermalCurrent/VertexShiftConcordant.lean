import Kpz.ThermalCurrent.VertexShiftImag

/-!
# Comparing cut calculations with the same gate and central Hamiltonian
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


variable {R' : Gate α d} {W : Train η R'} {G : GibbsLimit η β}

structure Concordant (U : Train η R) (W : Train η R') : Prop where
  gate : R = R'
  centre : ∀ n, U.centre n = W.centre n

namespace Concordant

variable (h : U.Concordant W)

include h

lemma bound (ha : U.NormBound β A D) : W.NormBound β A D := by
  intro ε hε
  simpa only [rms,h.centre] using ha ε hε

lemma half (ha : U.HalfBound β b A D) : W.HalfBound β b A D := by
  intro ε hε
  simpa only [rms,h.centre] using ha ε hε

lemma approx {x : G.form.H} (ha : U.Approximates G A x D) :
    W.Approximates G A x D := ha.centre_eq h.gate h.centre

lemma wave {k : ℝ} {N : ℕ} (ha : U.NormBound β (waveCut R A k N) D) :
    W.NormBound β (waveCut R' A k N) D := by
  have he := h.gate
  subst R'
  exact h.bound ha

lemma imag (ha : U.ImagBound β A Y D) : W.ImagBound β A Y D := by
  intro ε hε
  simpa only [Train.imagAverage,h.centre] using ha ε hε

end Concordant

lemma Compresses.stackTrain {F : G.form.H →L[ℂ] G.form.H}
    (h : U.Compresses G F) (j : ℕ) :
    (U.stackTrain j).Compresses G (F^j) := by
  induction j with
  | zero => rw [pow_zero]; exact compresses_unit G
  | succ j ih =>
    rw [Train.stackTrain,pow_succ']
    exact h.combine ih

end Train
end Kpz.ThermalTransport
