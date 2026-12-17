import Kpz.ThermalRegister.CellPlacement
import Kpz.ThermalCurrent.VertexCovariance

/-!
# The microscopic adjoint multiplet of a cell current

The current depends linearly on a microscopic spin. Pulling it back along
the cell map preserves the adjoint action and hence its Casimir. This uses
only conservation of the total spin in each interaction of two cells.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse Kpz.ThermalTransport.Difference
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.Yangian.Cells

variable {d m r o L x l N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α]

open Kpz.ThermalTransport Kpz.ThermalRegister.Response.Cell

variable [NeZero d] {η : Bond (d^m)}

def cellCurrent (η : Bond (d^m)) (r x : ℕ) : One d →ₗ[ℂ] Obs d (m*r) where
  toFun X := (cellMap d m r).symm (padL (d^m) 0 r x 2 (η.jcur2 (cellSpin X m)))
  map_add' X Y := by
    simp only [spin_add,Bond.jcur2,loc_add,Matrix.mul_add,Matrix.add_mul,
      add_sub_add_comm,smul_add,map_add]
  map_smul' z X := by
    simp only [spin_smul,Bond.jcur2,loc_smul,Matrix.mul_smul,Matrix.smul_mul,
      ← smul_sub,map_smul,RingHom.id_apply]
    rw [smul_comm]

theorem cellCurrent_apply (η : Bond (d^m)) (r x : ℕ) (X : One d) :
    cellCurrent η r x X = (cellMap d m r).symm (padL (d^m) 0 r x 2 (η.jcur2 (cellSpin X m))) := rfl

theorem cellCurrent_ad {p : One d} (hc : η.Conserves (cellSpin p m))
    (hx : x+2 ≤ r) (q : One d) :
    adM (sumSpin p (m*r)) (cellCurrent η r x q) = cellCurrent η r x (adM p q) := by
  apply (cellMap d m r).injective
  rw [ad_apply,cellCurrent_apply,cellCurrent_apply,map_sub,map_mul,map_mul,cellMap_spin,
    AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,← ad_apply,
    ThermalRegister.current_ad hc hx,cellSpin_ad]

theorem cellCurrent_adjoint (hc : ∀ i, η.Conserves (cellSpin (V.T i) m))
    (hx : x+2 ≤ r) :
    Adjoint V (fun i => cellCurrent η r x (V.T i)) := by
  intro a b
  rw [cellCurrent_ad (hc a) hx,ad_apply,V.comm,map_smul,map_sum]
  simp only [map_smul]

theorem cellCurrent_cas (hc : ∀ i, η.Conserves (cellSpin (V.T i) m))
    (hx : x+2 ≤ r) (v : Fin N → ℝ) :
    ∑ a, adM (sumSpin (V.T a) (m*r)) (adM (sumSpin (V.T a) (m*r))
      (cellCurrent η r x (V.act v))) = (G.Cadj:ℂ) • cellCurrent η r x (V.act v) := by
  have he := congrArg (cellCurrent η r x) (V.cas_act v)
  rw [Rep.cas,map_sum,map_smul] at he
  simp_rw [cellCurrent_ad (hc _) hx]
  exact he

theorem cellCurrent_support (hx : x+2 ≤ r) (q : One d) :
    OnSites (ThermalTransport.Difference.sites (m*r) (m*x) (m*2)) (cellCurrent η r x q) := by
  rw [cellCurrent_apply,cellMap_inv_pad hx]
  exact pad_support _

theorem cellCurrent_norm (η : Bond (d^m)) (hx : x+2 ≤ r) (q : One d) :
    ‖cellCurrent η r x q‖ ≤ ‖η.jcur2 (cellSpin q m)‖ := by
  rw [cellCurrent_apply,cellMap_inv_pad hx]
  have hs : m*x+m*2 ≤ m*r := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hx
  refine (Experiment.norm_padL_le hs _ _).trans ?_
  let X := η.jcur2 (cellSpin q m)
  have he : ‖cellMap d m 2 ((cellMap d m 2).symm X)‖ = ‖(cellMap d m 2).symm X‖ :=
    reindex_norm _ _
  rw [AlgEquiv.apply_symm_apply] at he
  exact he.symm.le

end Kpz.Yangian.Cells
