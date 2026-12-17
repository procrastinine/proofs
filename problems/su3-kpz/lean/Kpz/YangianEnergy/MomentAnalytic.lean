import Kpz.YangianEnergy.MomentBoost
import Kpz.YangianEnergy.RingAnalytic

/-!
# Real analyticity of the first spatial moment

A variation of any finite collection of conserved charges can be
grouped into one nearest-neighbour perturbation on a chain of
cells. The adjacent spin product is polynomially bounded on this
chain. The uniform real estimates and the zero-free disk therefore
give real analyticity on every parameter line.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Filter Topology Cells

theorem Periodic.analytic_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u : E → ℝ} (ha : ∀ x y, AnalyticAt ℝ (fun s : ℝ => u (x+s • y)) 0) (x y : E) :
    AnalyticOnNhd ℝ (fun s : ℝ => u (x+s • y)) Set.univ := by
  intro t _
  have h : AnalyticAt ℝ (fun s : ℝ => s-t) t := analyticAt_id.sub analyticAt_const
  have ht : AnalyticAt ℝ (fun s : ℝ => u (x+t • y+s • y)) (t-t) := by
    rw [sub_self]
    exact ha _ _
  refine (ht.comp (f := fun s : ℝ => s-t) h).congr (Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  rw [add_assoc,← add_smul,add_sub_cancel]

namespace RationalSquare

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem cell_commute [NeZero m] [NeZero n] {x y : Flows}
    (hx : width x ≤ m) (hy : width y ≤ m) (hl : 4 ≤ n) :
    Commute (hamiltonian hl (Q.localTerm hx).bond) (hamiltonian hl (Q.localTerm hy).bond) := by
  have hm := Nat.le_mul_of_pos_right m (NeZero.pos n)
  rw [← Q.flow_grouped hx hl, ← Q.flow_grouped hy hl]
  exact (Q.flow_commute (hx.trans hm) (hy.trans hm)).map (cellMap d m n)

theorem moment_analytic (x y : Flows) :
    AnalyticOnNhd ℝ (fun t : ℝ => Q.moment v (x+t • y)) Set.univ := by
  refine analytic_line ?_ x y
  intro X Y
  let m := width X + width Y + 1
  let _ : NeZero m := ⟨by unfold m; omega⟩
  have hx : width X ≤ m := by unfold m; omega
  have hy : width Y ≤ m := by unfold m; omega
  let q := cellSpin (V.act v) m
  let A (n : ℕ) := crossing (L := n*32) q (n*12) (n*16) (n*20)
  refine ring_analytic (k := 32) (A := A) (Q.localTerm hx).bond_herm (Q.localTerm hy).bond_herm
    (fun h => Q.cell_commute hx hy h) (D := (‖q‖*32)^2) (by positivity) 2 ?_ one_pos ?_
    (Q.moment_geometric v hx hy) (fun _ hs => Q.moment_curve_limit v hx hy hs)
  · refine Eventually.of_forall fun n => (crossing_norm ..).trans_eq ?_
    push_cast
    ring
  intro n _ hl s
  rw [momentCurve_eq,← gibbs_change (pack d m (n*32)),tilt_reindex,
    Q.flow_grouped hx hl,Q.flow_grouped hy hl,tilt_hamiltonian]
  exact congrArg (fun Z => (gibbs (hamiltonian hl
    (tilt (Q.localTerm hx).bond 1 (Q.localTerm hy).bond s)) 1 Z).re)
    (crossing_grouped _ _ _ _)

end RationalSquare
end Kpz.Yangian
