import Kpz.ThermalFlow.Grouping
import Kpz.ThermalRegister.CellOverlap
import Kpz.ThermalCells.CellSweep
import Kpz.ThermalVertex.Response
import Kpz.ThermalVertex.AutomaticSpin

/-!
# Ordered current coefficient in a cell

Grouping a sweep into cells preserves the single-spin part and
the entire ordered pair term, including pairs inside a cell. The
marked Gibbs expectation kills the first part. The other one is
the overlap determined by the hierarchy.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

open scoped InnerProductSpace
open Kpz.ThermalCurrent.ScalarBlock

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {N d m n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
    {R : Gate α d} {v : Fin N → ℝ} {η : Bond d} {ξ : Bond (d^m)}
    {s : ℕ} {Λ B D k χ β a b E : ℝ} {c : Flows}


theorem vertex_cell_le (R : Gate α d) (m : ℕ) (Z : Mat α) :
    vertexCost (cellGate R m) Z ≤ m * vertexCost R Z := by
  let X := auxHom α (Cfg d m) Z
  have hh : vertexCost (cellGate R m) Z =
      ‖encodeRegister α d m (X*R.Ug - R.Ug*X)‖ := by
    rw [map_sub,map_mul,map_mul,show encodeRegister α d m X = _ from
      extend_aux (encode d m).toAlgHom Z]
    rfl
  rw [hh]
  let f : PairM α (Cfg d m) →⋆ₐ[ℂ] PairM α (Fin (d^m)) :=
    { encodeRegister α d m with map_star' := fun W => encodeRegister_star W }
  refine (NonUnitalStarAlgHom.norm_apply_le f _).trans ?_
  have he : X * R.Ug - R.Ug * X = R.Ug * (registerSweep R Z m - X) := by
    rw [registerSweep,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,R.Ug_unitary.2,
      Matrix.one_mul]
  rw [he]
  exact (norm_mul_le ..).trans ((by rw [norm_unitary R.Ug_unitary.1,one_mul] :
    ‖R.Ug (r:=m)‖ * ‖registerSweep R Z m - X‖ = ‖registerSweep R Z m - X‖).trans_le
      (sweep_cost R Z m))

open Kpz.ThermalRegister.Response.Cell

omit [Nonempty α] [NeZero d] in
lemma grouped_error (he : SweepEstimate V v A R a b E) (m n : ℕ) :
    ‖ptrA (registerSweep (cellGate R m) (A.act v) n) -
      (a:ℂ) • sumSpin (cellSpin (V.act v) m) n - (b:ℂ) • order V (V.act v) m n‖ ≤
      E * (m:ℝ)^3 * (n:ℝ)^3 := by
  have hx : cellMap d m n (sumSpin (V.act v) (m*n)) =
      sumSpin (cellSpin (V.act v) m) n := charge_grouped _
  rw [sweep_cellGate,extend_ptrA,AlgEquiv.toAlgHom_apply,← hx,order,← map_smul,
    ← map_smul,← map_sub,← map_sub,cellMap,Matrix.coe_reindexAlgEquiv,reindex_norm]
  exact (he (m*n)).trans_eq (by rw [Nat.cast_mul,mul_pow,mul_assoc])

variable [NeZero m]

theorem cell_factor (Q : RationalSquare V) (hc : Periodic.width c + 1 ≤ m)
    (hv : 0 < V.cT) (v : Fin N → ℝ) (g : GibbsLimit (Q.cellEnergy hc) β)
    (hp : 0 < g.susceptibility (cellSpin (V.act v) m))
    (T : Scale (Z (Q.cellEnergy hc) β)) (k : ℝ) (hR : Rotates R A V)
    (he : SweepEstimate V v A R a b E) :
    let η := Q.cellEnergy hc
    let L := law η β T
    let q := cellSpin (V.act v) m
    let f := currentFunctional g q (cellGate R m) (A.act v) L k
    ‖f 1 * (g.susceptibility q:ℂ) - (b:ℂ) *
      (Kpz.ThermalHierarchy.overlap (Q.moment v) G.Cadj c β:ℂ)‖ ≤
      |k| * phaseCost η q L + E * (m:ℝ)^3 * markCost η q L := by
  let η := Q.cellEnergy hc
  let q := cellSpin (V.act v) m
  let B := fun n => ptrA (registerSweep (cellGate R m) (A.act v) n)
  have hb (n : ℕ) : ‖B n‖ ≤ 2 * ‖q‖ * (n:ℝ)^1 := by
    rw [pow_one,mul_comm]
    exact (ptr_sweep (cellGate R m) (A.ntr_act v) n).trans (mul_le_mul_of_nonneg_left
      (vertex_cost_le (rotate_group (rotates_act hR v) m)) (by positivity))
  have h' := marked_average η β (η.jcur2 q) (law η β T) hb (grouped_error he m)
    (marked_additive Q hc hR v β T Q.singleSpin hv (V.act v))
    (marked_order Q hc hR v β T)
    (current_eval g (cellSpin_star (V.act_herm v)) hp (cellGate R m) (A.act v) (law η β T) k)
  refine h'.trans_eq ?_
  unfold phaseCost markCost
  ring

end Kpz.ThermalFlow
