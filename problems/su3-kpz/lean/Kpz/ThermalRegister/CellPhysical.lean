import Kpz.ThermalRegister.PhysicalEstimates
import Kpz.ThermalCurrent.VertexQuadraticCell
import Kpz.ThermalCells.CellSweep
import Kpz.ThermalCells.CellRotations

/-!
# Transfer of a microscopic register through a cell state

After unpacking the state, invariance holds for the sum of all microscopic
spins. This suffices to use the one-site Casimir even though spin on the
cell itself is reducible.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Yangian.Cells Kpz.ThermalTransport Kpz.ThermalHierarchy
namespace Cell

variable {m : ℕ} [NeZero m]

open ResponsePair

omit [NeZero d] [NeZero m] in
lemma sum_cell (q : One d) : cellMap d m n (sumSpin q (m*n)) = sumSpin (cellSpin q m) n :=
  charge_grouped q

variable {s : ℕ} {h₀ u C : ℝ} {ξ : Bond (d^m)} [Nonempty α]

theorem block_estimate (P : Quadratic V α s h₀) (hs : 1 ≤ s)
    (hex : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) C (P.gate u) (leading P))
    (hc : ∀ a, ξ.Conserves (cellSpin (V.T a) m))
    (β : ℝ) (i : Fin N) (v : Fin N → ℝ) (j : ℕ) :
    ‖generator P v - (P.cell m u).blockMap ξ β j (generator P v) -
      ((G.Cadj:ℂ) / (2*(u:ℂ)^2) * (blockVariance ξ β (cellSpin (V.T i) m) j:ℂ)) •
        generator P v‖ ≤
      ((m:ℝ)^3 * ResponsePair.cost d C (V.act v)) * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 *
        ((j+1:ℕ):ℝ)^3 := by
  let X := (cellMap d m (j+1)).symm (state ξ β j)
  have hx : cellMap d m (j+1) X = state ξ β j := AlgEquiv.apply_symm_apply _ _
  have hp : 0 ≤ X := Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp (state_positive ξ β j)).submatrix (pack d m (j+1)))
  have hn : ntr X = 1 := by rw [← cellMap_ntr,hx,state_normalized]
  have hw : SpinInvariant V X := by
    intro a
    unfold Commute SemiconjBy
    apply (cellMap d m (j+1)).injective
    rw [map_mul,map_mul,hx,sum_cell]
    exact (state_invariant ξ β (hc a) j).eq
  have hv : (blockVariance ξ β (cellSpin (V.T i) m) j:ℂ) = spread X (V.T i) := by
    rw [← spread_real hp _ (V.herm i),spread,← cellMap_ntr,map_mul,map_mul,sum_cell,hx]
    rfl
  have ht : (P.cell m u).blockMap ξ β j (generator P v) =
      contract X (registerSweep (P.gate u) (generator P v) (m*(j+1))) := by
    rw [Quadratic.Register.block_apply,← hx]
    exact contract_cellGate _ _ _ _ _
  rw [ht,hv]
  refine (transfer_estimate P hs hex hp hn hw i v).trans_eq ?_
  rw [Nat.cast_mul]
  ring

end Cell
end Kpz.ThermalRegister.Response

