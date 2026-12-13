module

public import Squeezing.VelocityPointerCayley

@[expose] public section

/-!
# Uniform control of the measurement disturbance

The resolvent identity treats observables and time derivatives in the
same way. A small commutator with a measured observable controls the
disturbance, even though an individual outcome may have low probability.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {B M H : Op N} {β : ℝ}

theorem commute_sub (T A C : Op N) : comm T (A-C) = comm T A - comm T C := by
  simp only [comm_eq,mul_sub,sub_mul]
  abel

theorem commute_one (T : Op N) : comm T 1 = 0 := by rw [comm_eq,mul_one,one_mul,sub_self]

theorem commute_flip (T A : Op N) : comm T A = -(comm A T) := by
  rw [comm_eq,comm_eq,neg_sub]

theorem norm_flip (T A : Op N) : ‖comm T A‖ = ‖comm A T‖ := by
  rw [commute_flip,norm_neg]

theorem hs_flip (T A : Op N) : hs (comm T A) = hs (comm A T) := by
  rw [commute_flip,hs_sq_neg]
where
  hs_sq_neg (Y : Op N) : hs (-Y) = hs Y := by
    let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
    apply (sq_eq_sq₀ hs_nonneg hs_nonneg).mp
    simp only [hs_basis b,neg_apply,norm_neg]

theorem comm_mul_norm (T A C : Op N) : ‖comm T (A*C)‖ ≤
    ‖A‖*‖comm T C‖ + ‖comm T A‖*‖C‖ := by
  rw [leibniz]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem small_left (h : ‖M‖ ≤ 1) (T : Op N) : ‖M*T‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)

theorem small_right (h : ‖M‖ ≤ 1) (T : Op N) : ‖T*M‖ ≤ ‖T‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h)

namespace Meter

variable (p : Meter B)

theorem comm_inv (T : Op N) : comm T p.W = Complex.I • (p.W * comm T B * p.W) := by
  have he := leibniz T (1-Complex.I • B) p.W
  rw [p.right,commute_one,commute_sub,commute_one,zero_sub,comm_scalar,neg_mul,
    scalar_mul,←sub_eq_add_neg] at he
  have hf := congrArg (fun X => p.W * X) (sub_eq_zero.mp he.symm)
  simpa only [←mul_assoc,p.left,one_mul,mul_scalar] using hf

theorem comm_turn (T : Op N) :
    comm T p.U = (2:ℂ) • (Complex.I • (p.W * comm T B * p.W)) := by
  rw [p.turn_eq,commute_sub,commute_one,sub_zero,comm_scalar,p.comm_inv]

theorem inv_bound (T : Op N) : ‖comm T p.W‖ ≤ ‖comm T B‖ := by
  rw [p.comm_inv,norm_smul,Complex.norm_I,one_mul]
  exact (small_right p.contraction _).trans (small_left p.contraction _)

theorem turn_bound (T : Op N) : ‖comm T p.U‖ ≤ 2*‖comm T B‖ := by
  rw [p.turn_eq,commute_sub,commute_one,sub_zero,comm_scalar,norm_smul,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (p.inv_bound T) (by norm_num)

theorem turn_left (T : Op N) : ‖comm p.U T‖ ≤ 2*‖comm B T‖ := by
  rw [norm_flip,norm_flip B]
  exact p.turn_bound _

theorem double (T D : Op N) : ‖comm D (comm T p.U)‖ ≤
    2*‖comm D (comm T B)‖ + 4*‖comm D B‖*‖comm T B‖ := by
  rw [p.comm_turn,comm_scalar,comm_scalar,norm_smul,norm_smul,Complex.norm_ofNat,
    Complex.norm_I,one_mul]
  have hi := (comm_mul_norm D p.W (comm T B)).trans
    (add_le_add (mul_le_of_le_one_left (norm_nonneg _) p.contraction)
      (mul_le_mul_of_nonneg_right (p.inv_bound D) (norm_nonneg _)))
  have ho := (comm_mul_norm D (p.W * comm T B) p.W).trans
    (add_le_add (mul_le_mul (small_left p.contraction _) (p.inv_bound D) (norm_nonneg _)
      (norm_nonneg _)) ((mul_le_of_le_one_right (norm_nonneg _) p.contraction).trans hi))
  linarith only [ho]

theorem double_meter (s : Meter M) (T : Op N) : ‖comm s.U (comm T p.U)‖ ≤
    4*‖comm M (comm T B)‖ + 8*‖comm M B‖*‖comm T B‖ := by
  refine (p.double _ _).trans ?_
  have he := mul_le_mul_of_nonneg_right (s.turn_left B) (norm_nonneg (comm T B))
  linarith only [he,s.turn_left (comm T B)]

theorem inv_hs (T : Op N) : hs (comm p.W T) ≤ hs (comm B T) := by
  rw [hs_flip,hs_flip B,p.comm_inv,hs_smul,Complex.norm_I,one_mul]
  refine hs_mul_right.trans ((mul_le_of_le_one_left hs_nonneg p.contraction).trans ?_)
  exact hs_mul_left.trans (mul_le_of_le_one_left hs_nonneg p.contraction)

theorem thermal_cost (h : H.toLinearMap.IsSymmetric) (β : ℝ) :
    thermal H (comm H p.U) β ≤ 2 * (thermal H (comm H B) β +
      ‖comm H B‖*hs (comm B (gibbsRoot H β))) := by
  rw [p.comm_turn,thermal_smul h,thermal_smul h,Complex.norm_ofNat,Complex.norm_I,one_mul,
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine (thermal_mul h).trans ((mul_le_of_le_one_left thermal_nonneg p.contraction).trans ?_)
  exact (thermal_right h).trans (add_le_add
    (mul_le_of_le_one_left thermal_nonneg p.contraction)
    (mul_le_mul_of_nonneg_left (p.inv_hs _) (norm_nonneg _)))

end Meter

end Squeezing.Velocity.Pointer
