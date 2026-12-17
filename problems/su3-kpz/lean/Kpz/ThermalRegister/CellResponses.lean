import Kpz.ThermalRegister.CurrentPhysical
import Kpz.ThermalRegister.CellPhysical
import Kpz.ThermalRegister.CellMarked
import Kpz.ThermalCells.CellRows
import Kpz.ThermalCells.QuadraticBraid
import Kpz.ThermalCells.HierarchyTrain
import Kpz.ThermalCurrent.VertexReachCells
import Kpz.ThermalCurrent.VertexQuadraticCellState
import Kpz.ThermalVertex.AutomaticSpin

/-!
# A lower response for the entire finite hierarchy on a short-root site

The current couples to all ordered pairs, including those inside a cell.
The Gibbs state and its marked law refer to the chosen flow throughout.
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

open Kpz.ThermalCurrent.ShortRoot Kpz.ThermalCurrent.Quadratic

variable {s : ℕ} {h₀ u : ℝ}

omit [NeZero m] in
lemma grouped_rate [Nonempty α] {D : ℝ} {P : Quadratic V α s h₀}
    (hex : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) D (P.gate u) (leading P))
    (m : ℕ) :
    rate (cellGate (P.gate u) m) ≤
      (Fintype.card (Index (d^m)):ℝ)*2*m*(d:ℝ)^2*(2*D) * ((s:ℝ)/u) := by
  rw [rate,Response.charge]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((cellGate_sub_one _ _).trans (mul_le_mul_of_nonneg_left hex.op_norm (Nat.cast_nonneg m)))
    (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans_eq ?_
  ring

set_option maxHeartbeats 1600000 in
theorem ladder_responses (B : RationalSquare V) {c : Flows} (hc : Periodic.width c + 1 ≤ m)
    (g : GibbsLimit (B.cellEnergy hc) β) (T : Ladder V h₀)
    (hv : 0 < V.cT) (hx : V.act v ≠ 0) :
    g.PhysicalResponses (cellSpin (V.act v) m)
      (Kpz.ThermalHierarchy.overlap (B.moment v) G.Cadj c β:ℂ) := by
  have hy : v ≠ 0 := by
    intro h
    apply hx
    simp [h,Rep.act]
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  let ξ := B.cellEnergy hc
  let q := cellSpin (V.act v) m
  obtain ⟨S⟩ := scale_exists ξ β
  have hχ := g.susceptibility_positive q (cellSpin_trace (V.ntr_act v))
    (cellSpin_ne_zero (V.ntr_act v) hx)
  have hh : 0 < h₀ := by linarith [T.pos]
  obtain ⟨K,A,hK,hA,heq⟩ := Quadratic.cell_equilibrium hv hh B hc β S
  obtain ⟨a,C,ha,hC,hm⟩ := marked_estimates B hc hv hh B.singleSpin v β S hK.le
  obtain ⟨D,_,hex⟩ := expansions hv hh
  refine physical_of_pairings g T i.pos hv v q (cellSpin (V.T i) m)
    (cellSpin_star (V.act_herm v)) hχ _ S ((m:ℝ)^3 * ResponsePair.cost d D (V.act v))
    ((Fintype.card (Index (d^m)):ℝ)*2*m*(d:ℝ)^2*(2*D)) (lt_min hA ha) hC ?_
  intro α _ _ _ s P hs u hu hsmall hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hsmall
  obtain ⟨ρ,H,hn,_,hρ⟩ := heq P hs u hu h₁
  have hf := P.cell_fresh m hv u ξ β
  have hrot := rotate_group (rotate_generator P u v) m
  obtain ⟨train,_⟩ := (P.intertwines B u).train hc
  obtain ⟨X,hx₁,hx₂,hx₃⟩ := hf.physicalCut train g (B.cell_conservation hc v) hχ hrot
  have he' := hex P hs u hu
  exact ⟨P.cell m u,ρ,X,⟨hx₁,hx₂,hx₃⟩,hf,B.current_symmetry hc (P.rotate u) v,hrot,H,
    Quadratic.cell_limit H hv hr.large hn,block_estimate P hs he' (B.cell_basis hc) β i v,
    grouped_rate he' m,hm P hs u hu h₂ ρ hρ⟩

theorem generated_responses {L J : Type} [Fintype L] [Fintype J]
    {U : RootBasis V L J} {ρ θ ν τ : L → ℝ} {C : ShortRoot.Chain U ρ θ ν τ h₀}
    {T : Tower V h₀} (_hg : C.Generated T) (B : RationalSquare V) {c : Flows}
    (hc : Periodic.width c + 1 ≤ m) (g : GibbsLimit (B.cellEnergy hc) β)
    (hv : 0 < V.cT) (hx : V.act v ≠ 0) :
    g.PhysicalResponses (cellSpin (V.act v) m)
      (Kpz.ThermalHierarchy.overlap (B.moment v) G.Cadj c β:ℂ) :=
  ladder_responses B hc g (T.ladder hv) hv hx

end Cell
end Kpz.ThermalRegister.Response
