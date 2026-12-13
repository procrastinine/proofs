module

public import Squeezing.WeakAxisPairsPath
public import Squeezing.GraphSpinAngleShift

@[expose] public section

/-!
# Tapering the charge shift at small total spin

A piecewise linear weight keeps full strength up to a shifted spin
loss of N/8 and vanishes from N/4 onward. Each transfer is restricted
to its source and target charge and multiplied by N/2.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


namespace Filter

open GraphDynamics
open GraphSpin (P P_commute Band)
open GraphSpin.Angle (shift shift_star shift_image shift_source shift_norm P_shift)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_idem C_star C_charge P_C P_star Ladders)
open RotationSpectrum.Magnet (star_norm)
variable {p u z r : ℕ} {H K : Op N}
variable (s : Ladders N)

def weightAt (N l : ℕ) := min 1 (max 0 (2 - 8*((l:ℝ)+1)/N))

def window (N : ℕ) := GraphDynamics.weight N (weightAt N)

def profile (u z : ℕ) := ((N:ℂ)/2) • (shift s u z * window N)

def up := ∑ j ∈ range N, profile s (j+1) j
def down := ∑ j ∈ range N, profile s j (j+1)

theorem weight_nn (N l : ℕ) : 0 ≤ weightAt N l :=
  le_min zero_le_one (le_max_left _ _)

theorem weight_le (N l : ℕ) : weightAt N l ≤ 1 := min_le_left _ _

theorem weight_full (hn : 0 < N) (h : 8*((p:ℝ)+1) ≤ N) : weightAt N p = 1 := by
  have he : 8*((p:ℝ)+1)/N ≤ 1 := (div_le_one (by positivity)).mpr h
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem weight_zero (hn : 0 < N) (h : (N:ℝ) ≤ 4*((p:ℝ)+1)) : weightAt N p = 0 := by
  have he : 2 ≤ 8*((p:ℝ)+1)/N := (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [weightAt,max_eq_left (by linarith),min_eq_right zero_le_one]

theorem window_star (N : ℕ) : star (window N) = window N :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (weight_symm _ _)

theorem window_commute (h : Commute (casimir N) H) : Commute (window N) H :=
  weight_commute _ h

theorem window_shift (u z : ℕ) : Commute (window N) (shift s u z) := by
  unfold window GraphDynamics.weight
  apply Commute.sum_left
  intro l _
  exact HybridQuench.commute_scalar (P_shift s u z l) _

theorem window_charge (N j : ℕ) : Commute (window N) (C N j) :=
  (C_commute j (window_commute (Rotational.total_spin N).z).symm).symm

theorem profile_star (u z : ℕ) : star (profile s u z) = profile s z u := by
  rw [profile,profile,star_smul _ (shift s u z * window N),star_mul,window_star,shift_star,
    (window_shift s z u).eq]
  simp

theorem up_star : star (up s) = down s := by
  rw [up,down,star_sum (range N) (fun j => profile s (j+1) j)]
  exact sum_congr rfl fun j _ => profile_star s _ _

theorem down_star : star (down s) = up s := by rw [←up_star,star_star]

theorem profile_source (u z : ℕ) : profile s u z * C N z = profile s u z := by
  rw [profile,scalar_mul,mul_assoc,(window_charge N z).eq,←mul_assoc,shift_source]

theorem profile_image (u z : ℕ) : C N u * profile s u z = profile s u z := by
  rw [profile,mul_scalar,←mul_assoc,shift_image]

end Filter

end Pairs
end Squeezing.WeakAxis
