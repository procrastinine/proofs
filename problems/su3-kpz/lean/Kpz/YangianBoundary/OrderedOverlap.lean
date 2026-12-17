import Kpz.YangianBoundary.CellEnds
import Kpz.YangianBoundary.EndStrip
import Kpz.YangianBoundary.CellSecant

/-!
# The ordinary current overlap for all finite flows

The cell energy has two endpoint commutators with the ordered charge.
Each endpoint is separated from the local current, so imaginary-time
clustering removes the correction to the ordinary overlap. Thus the
bulk ordered product equals the same secant that controls cancellation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open BoundaryRow

omit [NeZero d] in
private lemma stripMoment_sub (H A B J : Obs d n) (t : ℝ) :
    stripMoment H t (A-B) J = stripMoment H t A J - stripMoment H t B J := by
  unfold stripMoment
  rw [← intervalIntegral.integral_sub
    ((continuous_weighted_strip H A J t).intervalIntegrable _ _)
    ((continuous_weighted_strip H B J t).intervalIntegrable _ _)]
  simp only [strip,imaginary,Matrix.sub_mul,gibbs_sub,mul_sub]

theorem cellStrip_limit : Tendsto (Q.cellStrip hc v β) atTop (𝓝 0) := by
  have h₁ := strip_vanish (Q.cell_zero_current hc v β) (Y:=fun n => Q.leftTerm v c m n)
    (K:=farCost Q c (V.act v)) (.of_forall fun n =>
      ⟨Or.inl (Q.leftTerm_bounds hc v n).1,(Q.leftTerm_bounds hc v n).2⟩)
  have h₂ := strip_vanish (Q.cell_zero_current hc v β) (Y:=fun n => Q.rightTerm v c m n)
    (K:=‖far Q m c (V.act v)‖) (.of_forall fun n =>
      ⟨Or.inr (Q.rightTerm_bounds v c m n).1,(Q.rightTerm_bounds v c m n).2⟩)
  have h := (h₁.sub h₂).const_mul (2:ℂ)
  rw [sub_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [cellStrip,Q.cell_order_derivative hc v hn,stripMoment_smul,stripMoment_sub]

theorem openOrdered_limit : Tendsto (Q.openOrdered hc v β) atTop
    (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) := by
  have h := (Q.cell_secant_limit hc v β).sub
    ((Q.cellStrip_limit hc v β).const_mul (Complex.I * (β:ℂ)))
  simpa only [add_sub_cancel_right,mul_zero,sub_zero] using h

theorem ordered_overlap :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) β
      (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
        cellMap d m (edges n+1) (ordered V (V.act v) (m*(edges n+1)))))
      atTop (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) := by
  simpa only [sub_sub_cancel,sub_zero,orderedProduct,cellOrder] using
    (Q.openOrdered_limit hc v β).sub (Q.ordered_same_limit hc v β)

/-- The intercell expression includes the exact one-cell contribution. -/
theorem ordered_overlap_split :
    Tendsto (fun n => bulkValue (Q.cellEnergy hc) β
      (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
        (acrossOrder V (V.act v) m (edges n+1) + ∑ j, loc j (insideOrder V (V.act v) m))))
      atTop (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) := by
  simpa only [ordered_grouped] using Q.ordered_overlap hc v β

end Kpz.Yangian.RationalSquare
