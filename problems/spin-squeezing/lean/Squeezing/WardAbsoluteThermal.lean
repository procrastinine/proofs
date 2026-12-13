module

public import Squeezing.WardAbsoluteCommutator
public import Squeezing.VelocityOrderedPath

@[expose] public section

/-!
# Removing the radial square root on the right

For S² = A* A, multiplication on the right by S+1 can only increase the
Hilbert–Schmidt norm. Moving that factor past the square root of the
density leaves the radial error A* A−1 and one commutator. This argument
does not require an inverse on the kernel of S.
-/

noncomputable section
namespace Squeezing.Ward.Absolute
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Velocity

variable {N k : ℕ} {H A B S : Op N} {β K C R T : ℝ}

theorem thermal_distance (w : Absolute A S) (h : H.toLinearMap.IsSymmetric) :
    thermal H (S-1) β ≤ thermal H (1-star A*A) β := by
  have he : (S+1)*(S-1) = -(1-star A*A) := by
    rw [add_mul,mul_sub,mul_one,one_mul,w.square]
    abel
  have hs : star (S+1) = S+1 := by
    rw [RotationSpectrum.Radius.star_plus,w.star_eq,star_one]
  rw [thermal_root h,←hs_star]
  refine (hs_shift w.positive).trans_eq ?_
  rw [←hs_star (A:=_*_),star_mul,star_star,hs,←mul_assoc,he,←thermal_root h,thermal_neg h]

theorem product_distance (w : Absolute A S) (h : H.toLinearMap.IsSymmetric) :
    thermal H (B*(S-1)) β ≤ thermal H (B*(1-star A*A)) β +
      ‖B*(S-1)‖ * hs (comm S (gibbsRoot H β)) := by
  have he : B*(S-1)*gibbsRoot H β*(S+1) =
      -(B*(1-star A*A))*gibbsRoot H β - B*(S-1)*comm S (gibbsRoot H β) := by
    have hs : (S-1)*(S+1) = -(1-star A*A) := by
      rw [sub_mul,mul_add,mul_one,one_mul,w.square]
      abel
    have hh : gibbsRoot H β*(S+1) = (S+1)*gibbsRoot H β - comm S (gibbsRoot H β) := by
      change _ = _ - (S*gibbsRoot H β-gibbsRoot H β*S)
      rw [mul_add,add_mul,mul_one,one_mul]
      abel
    have hu : B*(S-1)*(S+1) = -(B*(1-star A*A)) := by
      rw [mul_assoc,hs]
      apply ContinuousLinearMap.ext
      intro v
      rw [mul_apply_eq_comp,neg_apply,map_neg,neg_apply,mul_apply_eq_comp]
    rw [mul_assoc _ (gibbsRoot H β),hh,mul_sub,←mul_assoc,hu]
  rw [thermal_root h]
  refine (hs_shift w.positive).trans ?_
  rw [he]
  exact hs_sub.trans (add_le_add
    (le_of_eq ((thermal_root h).symm.trans (thermal_neg h))) hs_mul_left)

theorem root_rate (w : Absolute A S)
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2))
    (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K T) (hβ : 0 ≤ β) (hr : 0 < R) :
    hs (comm S (gibbsRoot H β)) ≤ 2*rootCost k K C β/R := by
  have ha := Velocity.root_rate (t:=0) a b h e hβ hr
  have hb := Velocity.root_rate (t:=0) b (by rw [star_star]; exact a) h e hβ hr
  rw [translate_zero] at ha hb
  have hn : 0 ≤ rootCost k K C β := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hs_nonneg (by positivity)).mp
  refine (w.commutator _).trans ?_
  rw [mul_div_assoc]
  linarith only [pow_le_pow_left₀ hs_nonneg ha 2,pow_le_pow_left₀ hs_nonneg hb 2,
    sq_nonneg (rootCost k K C β/R)]

end Squeezing.Ward.Absolute
