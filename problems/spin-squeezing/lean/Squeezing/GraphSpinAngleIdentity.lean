module

public import Squeezing.GraphSpinAngleTensor
public import Squeezing.GraphSpinAngleRecurrence

@[expose] public section

/-!
# The rank-two identity in raising and lowering coordinates
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry

def RankTwo (T : Op N) : Prop :=
  casimir N*T+T*casimir N =
      (6:ℂ) • T + (2:ℂ) • (jz N*T*jz N) +
      raising N*T*star (raising N)+star (raising N)*T*raising N

theorem adjoint_raising (N : ℕ) : star (raising N) = jx N - I • jy N := by
  have hx : star (jx N) = jx N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr jx_symmetric
  have hy : star (jy N) = jy N :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (transverse_symmetric _ _)
  rw [raising,star_add (jx N) (I • jy N),star_smul,hx,hy,Complex.star_def,
    Complex.conj_I,neg_smul I (jy N),sub_eq_add_neg]

theorem exchange_pair (T : Op N) :
    raising N*T*star (raising N)+star (raising N)*T*raising N =
      (2:ℂ) • (jx N*T*jx N + jy N*T*jy N) := by
  rw [adjoint_raising,raising]
  simp only [mul_sub,sub_mul,add_mul,mul_add,scalar_mul,mul_scalar,smul_smul,Complex.I_mul_I]
  module

theorem double_ad (A T : Op N) :
    ad A (ad A T) = A^2*T + T*A^2 - (2:ℂ) • (A*T*A) := by
  rw [ad_eq,ad_eq,sq,mul_sub,sub_mul]
  simp only [mul_assoc]
  module

theorem quad_rank (W : Mat N) : RankTwo (quad W) := by
  have h := eval_quad W
  simp only [double_ad] at h
  rw [RankTwo,add_assoc ((6:ℂ) • _ + _),exchange_pair]
  change (jx N^2+jy N^2+jz N^2)*quad W+quad W*(jx N^2+jy N^2+jz N^2) = _
  rw [add_mul,add_mul,mul_add (quad W),mul_add (quad W)]
  rw [←h]
  module

theorem raise_quad (W : Mat N) :
    ad (raising N) (quad W) = (3:ℂ) • ad (raising N) (component Z W) := by
  have h := DiffuseSpin.isotropic W
  have hh : Commute (V W W W) (raising N) :=
    h.x.add_right (HybridQuench.commute_scalar h.y.symm _).symm
  rw [quad,map_sub,map_smul,fixed hh,sub_zero]

end Squeezing.GraphSpin.Angle
