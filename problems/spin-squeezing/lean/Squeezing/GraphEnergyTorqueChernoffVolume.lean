module

public import Squeezing.GraphEnergyTorqueChernoffTail

@[expose] public section

/-!
# Local sources of arbitrary total strength

A source with strength at most J per site and total strength at most JV
may occupy just part of the system. Its squared fluctuation scale is V.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}
variable {V A : ℝ}


theorem fluctuation (f : Expansion D k J (J*V)) (hv : 0 < V) :
    Fluctuation D k (J*Real.sqrt V) (Real.sqrt V) := by
  rw [Fluctuation,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hv).ne',
    mul_assoc,←sq,Real.sq_sqrt hv.le]
  exact f

theorem local_nested (f : Expansion D k J (J*V)) (a : Expansion H l K (K*N))
    (hk : l ≤ k) (hv : 0 < V) :
    Nested D H (Real.sqrt V) (radiusCost k J K * Real.sqrt V) := by
  rw [show radiusCost k J K * Real.sqrt V = radiusCost k (J*Real.sqrt V) K by
    unfold radiusCost; ring]
  exact nested (fluctuation f hv) a hk (Real.sqrt_pos.mpr hv)

def localSourceCost (k : ℕ) (β K J A B : ℝ) :=
  sourceCost β (radiusCost k J K) J (max B (radiusCost k J K)) A

theorem local_source (h : H.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (a : Expansion H k K (K*N)) (f : Expansion D k J (J*V))
    (hv : 0 < V) (hc : 0 ≤ c)
    (hp : ∀ x : ℝ, B*|x| ≤ 1 → Capped ((-β:ℂ) • H + (x:ℂ) • D)
      (logZ H β+(c+A*V*x^2))) (x : ℝ) :
    mgf H D β x ≤ Real.exp (c+localSourceCost k β K J A B*V*x^2) := by
  let L := radiusCost k J K
  let R := Real.sqrt V
  have hr : 0 < R := Real.sqrt_pos.mpr hv
  have he : R^2 = V := Real.sq_sqrt hv.le
  have hl : 0 ≤ L := radiusCost_nonneg _ f.positive a.positive
  have hj := f.positive
  have hp' : ∀ y : ℝ, max B L*R*|y| ≤ R → Capped ((-β:ℂ) • H + (y:ℂ) • D)
      (logZ H β+(c+A*V*y^2)) := by
    intro y hy
    apply hp
    apply le_of_mul_le_mul_right _ hr
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left B L) hr.le) (abs_nonneg _)).trans hy
  have hn : ‖D‖ ≤ J*R*R := by rw [mul_assoc,←sq,he]; exact f.norm
  have hs : sourceCost β (L*R) (J*R) (max B L*R) (A*V) =
      localSourceCost k β K J A B*V := by
    change max _ _ = max (A+|β| *L^2/2) (J*max B L)*V
    rw [max_mul_of_nonneg _ _ hv.le]
    congr 1 <;> rw [←he] <;> ring
  rw [←hs]
  exact source_bound h hd (local_nested f a le_rfl hv) hr (mul_nonneg hl hr.le)
    (mul_le_mul_of_nonneg_right (le_max_right B L) hr.le) (mul_nonneg hj hr.le) hn hc hp' x


end Squeezing.GraphEnergy.TorqueChernoff
