import Kpz.ThermalDefect.LinearResponse
import Kpz.ThermalCells.EndpointBound

/-!
# A bound uniform in the register

The constant depends on the physical walk and the chosen flow. In
particular it is unchanged if the number of rows in a product or
the size of each representation is increased.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


open Kpz.Yangian.BoundaryRow

variable [Nonempty ι] {A : ℝ}

theorem response_bound (Q : RationalSquare V) (hf : Smooth F)
    (hc : width c ≤ m) (ha : BoundedJets m F A) :
    ‖response Q m F c‖ ≤ chargeCost Q m c * A := by
  let L : PairM ι (Cfg d m) →⋆ₐ[ℂ] PairM ι (Fin (d^m)) :=
    { encodeRegister ι d m with map_star' := fun X => encodeRegister_star X }
  unfold response
  refine (NonUnitalStarAlgHom.norm_apply_le L _).trans ?_
  rw [chargeCost,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul, mul_assoc]
  have hn := width_le.mp hc i hi
  exact mul_le_mul_of_nonneg_left (endpoint_bound hf ha (by omega : i ≤ m-1)) (abs_nonneg _)

section
open scoped Matrix.Norms.Operator
omit [Nonempty ι] [DecidableEq ι] [NeZero d] [NeZero m] in
lemma value_at (X : Fin m → Term ι d) (j : ℕ) :
    BoundaryRow.jet (polynomial X) j = if h : j < m then X ⟨j,h⟩ else 0 :=
  polynomial_jet X j
omit [Nonempty ι] [DecidableEq ι] [NeZero d] [NeZero m] in
lemma regular_poly (X : Fin m → Term ι d) : Smooth (polynomial X) := polynomial_smooth X
end

theorem registerMap_bound (Q : RationalSquare V) (hc : width c ≤ m)
    (X : Fin m → Term ι d) :
    ‖registerMap ι Q m c X‖ ≤ chargeCost Q m c * ‖X‖ := by
  refine response_bound Q (regular_poly X) hc (fun j _ => ?_)
  rw [value_at]
  split
  · exact norm_le_pi_norm X _
  · rw [norm_zero]
    exact norm_nonneg _

end Kpz.ThermalDefect
