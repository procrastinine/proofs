import Kpz.YangianBoundary.SpinProjection

/-!
# Pressure normalized to the field direction

Multiplication by a nonnegative constant preserves the finite
splitting because a cell may be given an arbitrary nonnegative
weight. This accounts for the longitudinal projection.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

def weighted (v : Fin N → ℝ) (A : Cell Flows) : Cell Flows :=
  { A with weight := sizeSq v * A.weight
           nonneg := mul_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) A.nonneg }

lemma weighted_value (v : Fin N → ℝ) (A : Cell Flows) (x : Flows) :
    (weighted v A).value x = sizeSq v * A.value x := mul_assoc ..

def longitudinal (u μ : ℝ) (n : ℕ) (x : Flows) :=
  sizeSq v * physical Q v μ u n x

def longitudinal_splitting (u : ℝ) : Splitting (longitudinal Q v u μ) where
  cell m n k := weighted v ((corrected Q v μ u).cell m n k)
  move m n k x := by rw [weighted_value,weighted_value,(corrected Q v μ u).move]
  limit m n x := by
    simpa only [weighted_value,longitudinal,mul_add] using
      ((corrected Q v μ u).limit m n x).const_mul (sizeSq v)

theorem longitudinal_limit (x : Flows) :
    Tendsto (fun u => u^2 * (longitudinal Q v u μ 1 x - longitudinal Q v u μ 0 x))
      atTop (𝓝 (-∑ j, spin V v j μ * projected Q v j x μ)) := by
  rw [projection,← mul_neg]
  refine ((single Q v μ x).const_mul (sizeSq v)).congr' ?_
  filter_upwards with u
  unfold longitudinal
  ring

end Kpz.Yangian.BoundaryRow
