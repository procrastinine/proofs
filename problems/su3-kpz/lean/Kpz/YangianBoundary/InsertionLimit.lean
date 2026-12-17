import Kpz.YangianBoundary.EdgeZero

/-!
# A single additional rapidity

The untouched spin sees the entire field. At order two in the inverse
rapidity its response pairs with that of the physical boundary. The
scalar term in the scattering matrix cancels the pressure gauge exactly.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)

def pairing (x : Flows) :=
  ∑ b, polarization V v (V.T b) μ * edge Q v x (V.T b) μ

lemma insertion_error (x : Flows) (u : ℝ) :
    |u^2 * excess Q v μ u x + (pairing Q v μ x - Q.S.pair.x Q.root * x 0)| ≤
      localError Q x u := by
  have h := tendsto_finsetSum univ (fun b _ =>
    ((edge_limit Q v μ x (V.T b)).comp (tendsto_add_atTop_nat 1)).const_mul
      (polarization V v (V.T b) μ))
  refine le_of_tendsto (((isolated_limit Q v μ u x).const_mul (u^2)).add
    (h.sub_const (Q.S.pair.x Q.root * x 0))).abs ?_
  filter_upwards [eventually_ge_atTop (width x)] with n hn
  have he := isolated_error Q v μ (show width x < n+1 by omega) u
  rw [leading_mean, Nat.add_sub_cancel] at he
  simpa only [Function.comp_apply,edgeCurve_eq] using he

theorem single (x : Flows) :
    Tendsto (fun u : ℝ => u^2 * (physical Q v μ u 1 x - physical Q v μ u 0 x))
      atTop (𝓝 (-pairing Q v μ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (localError_zero Q x)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [Real.norm_eq_abs,physical_difference,show
      u^2 * (excess Q v μ u x - Q.S.pair.x Q.root / u^2 * x 0) - -pairing Q v μ x =
      u^2 * excess Q v μ u x + (pairing Q v μ x - Q.S.pair.x Q.root * x 0) by
        field_simp
        ring]
  exact insertion_error Q v μ x u

end Kpz.Yangian.BoundaryRow
