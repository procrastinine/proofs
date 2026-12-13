module

public import Squeezing.WeakAxisPairsFilterCharge

@[expose] public section

/-!
# Comparing a ladder coefficient to its tapered approximation

The comparison uses a difference of squares and is uniform in the
charge. In either direction the quadratic term uses the input charge,
so it can be summed directly over a vector.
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

open ProductEnergy (raising Charged)
open GraphEnergy.Gaussian.Balance (site_next)
open GraphEnergy.Gaussian.Balance.Packet (C_mul C_zero)
open GraphSpin.Angle (charge_sum charge_parseval neutral_sum Step)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site

open GraphSpin.Angle (height adjacent step)
variable {x y : ℝ}

theorem radical (x : ℝ) (hy : 0 ≤ y) :
    |Real.sqrt x-y| * y ≤ |x-y^2| := by
  refine (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (Real.sqrt_nonneg x)) (abs_nonneg (Real.sqrt x-y))).trans ?_
  rw [←abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) hy),←abs_mul,
    mul_comm,←sq_sub_sq,Real.sq_sqrt']
  have he := abs_max_sub_max_le_max x (0:ℝ) (y^2) (0:ℝ)
  simpa only [max_eq_left (sq_nonneg y),sub_self,abs_zero,max_eq_left (abs_nonneg (x-y^2))] using he

theorem charge_step (hedge : adjacent p u z) :
    |chargeAt N p*(chargeAt N p + 1)| ≤ 2*(chargeAt N z)^2 + 1 := by
  rcases hedge with ⟨_,hz⟩|⟨_,hz⟩ <;> subst z
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (chargeAt N p-1),sq_nonneg (chargeAt N p+1)]
  · rw [site_next,abs_le]
    constructor <;> nlinarith [sq_nonneg (chargeAt N p),sq_nonneg (chargeAt N p+2)]

theorem radial (hn : 0 < N) (hr : r ≤ N) (hedge : adjacent p u z) :
    |height N p r - (N:ℝ)/2| ≤ 4*((r:ℝ)+1+(chargeAt N z)^2/N) := by
  have hp : (0:ℝ) < N := by positivity
  have hp' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast hr
  have hr₀ := Nat.cast_nonneg (α:=ℝ) r
  have hd := abs_le.mp (charge_step (N:=N) hedge)
  rw [height,step]
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < N/2 by positivity)).mp
  refine (radical _ (by positivity)).trans ?_
  have he : 4*((r:ℝ)+1+(chargeAt N z)^2/N)*(N/2) =
      2*((r:ℝ)+1)*N+2*(chargeAt N z)^2 := by field_simp; ring
  rw [he,abs_le,GraphSpin.spin]
  constructor <;> linarith only [hd.1,hd.2,hp',hr₀,sq_nonneg (r:ℝ),
    mul_nonneg hr₀ (sub_nonneg.mpr hr'),mul_le_mul_of_nonneg_right hp' hr₀]

theorem profile_error (hn : 0 < N) (hr : r ≤ N) (hedge : adjacent p u z) :
    |height N p r - (N:ℝ)/2*weightAt N r| ≤ 8*((r:ℝ)+1+(chargeAt N z)^2/N) := by
  have he : |(N:ℝ)/2 - (N:ℝ)/2*weightAt N r| ≤ 4*((r:ℝ)+1) := by
    by_cases h : 8*((r:ℝ)+1) ≤ N
    · rw [weight_full hn h,mul_one,sub_self,abs_zero]
      positivity
    rw [abs_of_nonneg (sub_nonneg.mpr
      (mul_le_of_le_one_right (by positivity) (weight_le N r)))]
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (weight_nn N r)]
  refine (abs_sub_le _ ((N:ℝ)/2) _).trans ((add_le_add (radial hn hr hedge) he).trans ?_)
  linarith only [show 0 ≤ (chargeAt N z)^2/N by positivity]
end Filter

end Pairs
end Squeezing.WeakAxis
