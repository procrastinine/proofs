module

public import Squeezing.SpectrumRadius

@[expose] public section

/-!
# The radial correction preserves the charge step and static estimates
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

open Radius

theorem charge_adjoint : star m.A*m.Q - m.Q*star m.A = star m.A := by
  have hh := congrArg star m.raises
  have he : star m.Q = m.Q := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr m.hQ
  rw [star_minus,star_mul,star_mul,he] at hh
  exact hh

theorem invariant : Commute m.Q (star m.A*m.A) := by
  show m.Q * (star m.A*m.A) = _
  have he : m.Q * star m.A = star m.A*m.Q - star m.A := by
    exact (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp m.charge_adjoint).trans
      (add_comm ..))).symm
  rw [←mul_assoc,he,sub_mul,mul_assoc,←mul_sub]
  rw [show m.Q * m.A - m.A = m.A*m.Q by
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp m.raises).trans (add_comm ..))]
  rw [mul_assoc]

theorem correct_raise : m.Q*correct m.A - correct m.A*m.Q = correct m.A := by
  have hc : Commute m.Q (factor (star m.A*m.A)) := by
    unfold factor
    exact (Commute.one_right _).add_right (HybridQuench.commute_scalar
      ((Commute.one_right _).sub_right m.invariant).symm _).symm
  rw [correct,←mul_assoc,mul_assoc m.A,hc.symm.eq,←mul_assoc,←sub_mul,m.raises]

def corrected : Magnet N where
  H := m.H
  Q := m.Q
  A := correct m.A
  hH := m.hH
  hQ := m.hQ
  conserved := m.conserved
  raises := m.correct_raise

theorem star_norm (A : Op N) : ‖star A‖ = ‖A‖ := by
  rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]


theorem radial_bound (β : ℝ) (hk : 1 ≤ k) (hn : ‖m.A‖^2 ≤ k) :
    m.corrected.radial β ≤ coeff k^2*m.radial β := by
  have hx : ‖star m.A*m.A‖ ≤ k := by
    apply (norm_mul_le _ _).trans
    rwa [star_norm,←sq]
  change gibbs m.H (star (star (correct m.A)*correct m.A-1)*
      (star (correct m.A)*correct m.A-1)) β ≤ _
  rw [correct_sq,radial,m.frame.weighted,m.frame.weighted,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expval_sq,expval_sq,mul_left_comm (coeff k^2),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (lip_vec hk hx _) 2) (m.frame.prob_pos β i).le

theorem comm_bound (hn : ‖m.A‖^2 ≤ k) :
    ‖star m.corrected.A*m.corrected.A-m.corrected.A*star m.corrected.A‖ ≤
      coeff k*‖star m.A*m.A-m.A*star m.A‖ := by
  change ‖star (correct m.A)*correct m.A-correct m.A*star (correct m.A)‖ ≤ _
  rw [correct_sq,correct_rev]
  apply lip ((sq_nonneg _).trans hn)
  · apply (norm_mul_le _ _).trans
    rwa [star_norm,←sq]
  · apply (norm_mul_le _ _).trans
    rwa [star_norm,←sq]

end Magnet

end Squeezing.RotationSpectrum
