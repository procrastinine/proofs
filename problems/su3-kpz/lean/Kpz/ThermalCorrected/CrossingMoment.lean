import Kpz.ThermalCorrected.CutFormula
import Kpz.ThermalState.CutLimit
import Kpz.ThermalState.PairError

/-!
# Absolute convergence of the first moment for a centred spin

Clustering controls both spins of a pair even when one is near a
free end. For a fixed separation it suffices to take the limit of
the pair a fixed distance from the cut.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

variable {d m m' n r : ℕ} [NeZero d] {M β C : ℝ} {η : Bond d} {q : One d}

lemma spin_moment_decay (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (z : ℤ) :
    |spinCorrelation η q β z| ≤ B.q * (B.coeff * ‖q‖^2) * B.rho^z.natAbs := by
  have h₁ := B.qpos
  have h₂ := B.coeff_pos
  exact (pair_bulk B hm hz z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one B.rho_pos.le B.rho_lt.le (by omega)) (by positivity))

theorem spin_moment_summable (hz : ZeroSpin η β q) :
    Summable (fun j : ℕ => ((j+1:ℕ):ℝ) * spinCorrelation η q β (j+1:ℕ)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=B.rho)
    (by rw [Real.norm_eq_abs,abs_of_pos B.rho_pos]; exact B.rho_lt)
  suffices hs' : Summable (fun j : ℕ => (j:ℝ)*spinCorrelation η q β (j:ℤ)) from
    (summable_nat_add_iff 1).mpr hs'
  refine (hs.mul_left (B.q * (B.coeff * ‖q‖^2))).of_norm_bounded fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_one,mul_left_comm]
  have hb := spin_moment_decay B le_rfl hz (j:ℤ)
  rw [Int.natAbs_natCast] at hb
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

/-- A cut in an open chain measures the first moment of the infinite-chain
spin correlation. -/
theorem spin_crossing_limit (hq : qᴴ = q) (hz : ZeroSpin η β q) :
    Tendsto (finiteCrossing η q β) atTop (𝓝 (crossingMoment (spinCorrelation η q) β:ℂ)) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  have h₁ := B.qpos
  have h₂ := B.coeff_pos
  have hn : 0 ≤ B.q * (B.coeff * ‖q‖^2) := by positivity
  refine tendsto_crossing_of_quadrant
    (summable_crossing_of_decay hn B.rho_pos.le B.rho_lt (spin_moment_decay B le_rfl hz))
    (tendsto_quadrant_of_pair B.rho_pos.le B.rho_lt
      (K:=B.q*B.pairConstant q) (fun _ i j hi hi' => pair_error B le_rfl hz hq i j hi hi'))
    hn B.rho_pos.le B.rho_lt ?_
  exact fun _ i _ j _ => pair_finite B le_rfl hz i j

theorem middle_limit (η : Bond d) (β : ℝ) (A : Obs d 2) :
    Tendsto (fun n => gibbs (chainH η n) β
      (padL d 0 (edges n+1) (middle n).val 2 A)) atTop (𝓝 (bulkValue η β A)) := by
  refine bulk_tendsto η β A _ fun c => ?_
  filter_upwards [eventually_ge_atTop c] with n hn
  exact ⟨n+1,n,by omega,hn,(window_eq η β A (l:=n+1) (r:=n) (n:=edges n) (by unfold edges; omega)).symm⟩


end Kpz.ThermalState
