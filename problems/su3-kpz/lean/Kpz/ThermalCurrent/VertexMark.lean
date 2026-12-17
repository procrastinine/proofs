import Kpz.ThermalCurrent.VertexOnSpin
import Kpz.ThermalRegister.CurrentDual

/-!
# Averaging a repeatedly scattered current on its marked interval

The one-step current cancellation removes the entire current
multiplet. Subsequent errors contribute through the small change
of the physical expectation from one step to the next.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {γ : Type} [Fintype γ] [DecidableEq γ]

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {R : Gate α d} {c : ℂ} {H : Fin N → Matrix α α ℂ}
    {ε : ℝ} {P : Obs d n} {X : Joint γ d n}

open Kpz.ThermalState.Block Kpz.ThermalRegister

variable [NeZero d] {η : Bond d} {y : Fin N → ℝ}
    {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} {F : LaxData S ι}
    (h₁ : F.R1) (hs : 1 ≤ s) {B : FamilySize F} {T : Fin N → Obs d 2}

theorem state_iterate [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2)
    (hb : B.Good s) (ht : CurrentDual η S.V T) {x : ℕ} (hx : x+2 ≤ n)
    (hp : 0 ≤ P) (hn : ntr P = 1) (hw : SpinInvariant S.V P)
    (hz : ∀ v, currentOut η (laxGate F h₁ s hs 0) P x (S.V.act v) = 0)
    (v : Fin N → ℝ) (k : ℕ)
    (hsize : 2 * (k:ℝ) * (stableCost η B T * (1+2*(n:ℝ)) / s) ≤ 1) :
    let R := laxGate F h₁ s hs 0
    let X := padL d 0 n x 2 (η.jcur2 (S.V.act v))
    ‖contract P (stackValue R k X)‖ ≤
      (k:ℝ)^2 * (averageCost B * (n:ℝ)^2 / s) *
        (stableCost η B T * (1+2*(n:ℝ)) / s) * ‖η.jcur2 (S.V.act v)‖ := by
  have hd := stableCost_nonneg η B T
  have hu := averageCost_nonneg B
  have ha : Averaged (laxGate F h₁ s hs 0) P
      (averageCost B * (n:ℝ)^2 / s) :=
    averaged h₁ hs hb hp hn hw
  have hh : Stable (laxGate F h₁ s hs 0) (currents η S.V n x)
      (stableCost η B T * (1+2*(n:ℝ)) / s) :=
    stable h₁ hs he h₂ hb ht hx
  exact stack_current he S.h_inv hw hx hz ha hh (by positivity) (by positivity) v k hsize

theorem mark_iterate [Nonempty (ι s)] (he : η.h = toCfg S.h) (h₂ : F.R2)
    (hk : F.κX ≠ 0) (h₆ : F.R6 y) (hy : y ≠ 0) (Sec : LaxData.Sectors (F.aux s).T)
    (hb : B.Good s) (ht : CurrentDual η S.V T) (β : ℝ) (m : Mark)
    (v : Fin N → ℝ) (k : ℕ)
    (hsize : 2 * (k:ℝ) * (stableCost η B T * (1+2*(Mark.width m:ℝ)) / s) ≤ 1) :
    let R := laxGate F h₁ s hs 0
    let X := padL d 0 (Mark.width m) (Mark.left m) 2 (η.jcur2 (S.V.act v))
    ‖contract (Mark.matrix η β m) (stackValue R k X)‖ ≤
      (k:ℝ)^2 * (averageCost B * (Mark.width m:ℝ)^2 / s) *
        (stableCost η B T * (1+2*(Mark.width m:ℝ)) / s) * ‖η.jcur2 (S.V.act v)‖ := by
  exact state_iterate h₁ hs he h₂ hb ht (Mark.bounds m)
    (Mark.nonnegative η β m) (Mark.normalized η β m) (mark_invariant he S.h_inv β m)
    (mark_current_zero he h₁ hk h₆ hy hs Sec hb.variance.ne' β m) v k hsize

end Turn
end Kpz.ThermalCurrent
