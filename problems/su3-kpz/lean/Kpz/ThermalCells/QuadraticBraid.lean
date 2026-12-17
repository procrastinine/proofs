import Kpz.Yangian.QuadraticTrain
import Kpz.ThermalCells.CellInterchange

/-!
# A quadratic gate crosses every physical cell

Regularity and smoothness hold for the full real spectral line,
including zero rapidity.
-/

noncomputable section
open Matrix Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.Operator ContDiff Kronecker

namespace Kpz.ThermalCurrent.Quadratic

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

lemma smooth_gate : Periodic.Smooth (fun u => (P.gate u).R) := by
  have hr : ContDiff ℝ ∞ (r s h) := by
    unfold r
    apply ContDiff.sqrt (by fun_prop)
    intro u
    rw [← r_sq]
    exact pow_ne_zero _ (r_pos s P.pos u).ne'
  have ht : ContDiff ℝ ∞ (fun u : ℝ => (u:ℂ)) := Complex.ofRealCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun u => (r s h u : ℂ)⁻¹) := by
    apply (ht.comp hr).inv
    intro u
    change (r s h u : ℂ) ≠ 0
    exact_mod_cast (r_pos s P.pos u).ne'
  apply hi.smul
  unfold L
  fun_prop

theorem intertwines [Nonempty α] [NeZero d] (Q : RationalSquare V) (u : ℝ) :
    Intertwines Q (P.gate u) (fun z => (P.gate (u-z)).R) where
  smooth := P.smooth_gate.comp (contDiff_const.sub contDiff_id)
  unitary z := (P.gate (u-z)).unit_left
  braid z := by simpa only [sub_zero] using P.braid Q u z 0

end Kpz.ThermalCurrent.Quadratic
