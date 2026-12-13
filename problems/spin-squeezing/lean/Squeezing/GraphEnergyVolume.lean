module

public import Squeezing.GraphEnergyMeanPhase

@[expose] public section

/-!
# The volume factor of the uniform mode

Below the transition the relevant number of distinguishable planar
polarizations grows inversely with the distance to criticality.
Finite size limits this number to order the square root of the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}

def width (N : ℕ) (u : ℝ) :=
  ((Real.sqrt N)⁻¹ + max (2-u) 0)⁻¹

theorem width_pos (hn : 0 < N) (u : ℝ) : 0 < width N u := by
  unfold width
  have hh := le_max_right (2-u) (0:ℝ)
  positivity

theorem width_le (hn : 0 < N) (u : ℝ) : width N u ≤ Real.sqrt N := by
  rw [width,inv_le_comm₀ (add_pos_of_pos_of_nonneg (by positivity) (le_max_right _ _))
    (by positivity)]
  exact le_add_of_nonneg_right (le_max_right _ _)

theorem width_sq (hn : 0 < N) (u : ℝ) : width N u ^2 ≤ N :=
  (pow_le_pow_left₀ (width_pos hn u).le (width_le hn u) 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

theorem width_gap (hn : 0 < N) (u : ℝ) : max (2-u) 0 * width N u ≤ 1 := by
  have hx := width_pos hn u
  apply le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity : 0 ≤ (Real.sqrt N)⁻¹)) hx.le)
  exact (mul_inv_cancel₀ (add_pos_of_pos_of_nonneg (by positivity)
    (le_max_right (2-u) (0:ℝ))).ne').le

theorem width_of_ordered (N : ℕ) (hu : 2 ≤ u) :
    width N u = Real.sqrt N := by
  rw [width,max_eq_right (sub_nonpos.mpr hu),add_zero,inv_inv]

end Squeezing.GraphEnergy.Volume
