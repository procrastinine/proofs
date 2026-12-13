module

public import Squeezing.WardPrepared
public import Squeezing.VelocityPath

@[expose] public section

/-!
# Definite charge and equality of the two norms

A charged observable takes each charge sector to a single translated
sector. Its squared absolute value is invariant, so any preparation
preserving invariant means gives it the original thermal norm.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Mixed

variable {N : ℕ} {σ H Q A B : Op N} {β r s : ℝ}

def Charged (Q A : Op N) (r : ℝ) := comm Q A = (r:ℂ) • A

namespace Charged

theorem eq (h : Charged Q A r) : Q*A-A*Q = (r:ℂ) • A := h

theorem zero : Charged Q A 0 ↔ Commute Q A := by
  change Q*A-A*Q = ((0:ℝ):ℂ) • A ↔ Q*A=A*Q
  rw [Complex.ofReal_zero]
  have he : (0:ℂ) • A = 0 := by
    apply ContinuousLinearMap.ext; intro x
    rw [smul_apply,zero_smul]
    rfl
  rw [he,sub_eq_zero]

theorem one (h : Q*A-A*Q=A) : Charged Q A 1 := by
  change Q*A-A*Q = ((1:ℝ):ℂ) • A
  rw [Complex.ofReal_one,one_smul,h]

theorem identity (Q : Op N) : Charged Q 1 0 := zero.mpr (Commute.one_right _)

theorem smul (h : Charged Q A r) (z : ℂ) : Charged Q (z • A) r := by
  change Q*(z • A)-(z • A)*Q = _
  rw [mul_scalar,scalar_mul,←scalar_sub,h.eq,smul_comm]

theorem mul (h : Charged Q A r) (g : Charged Q B s) : Charged Q (A*B) (r+s) := by
  have he : Q*(A*B)-(A*B)*Q = (Q*A-A*Q)*B + A*(Q*B-B*Q) := by
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  change Q*(A*B)-(A*B)*Q = _
  rw [he,h.eq,g.eq,scalar_mul,mul_scalar,Complex.ofReal_add]
  apply ContinuousLinearMap.ext; intro v
  rw [add_apply,smul_apply,smul_apply,smul_apply,add_smul]

theorem add (h : Charged Q A r) (g : Charged Q B r) : Charged Q (A+B) r := by
  change Q*(A+B)-(A+B)*Q = _
  rw [mul_add,add_mul,add_sub_add_comm,h.eq,g.eq]
  apply ContinuousLinearMap.ext; intro v
  rw [add_apply,smul_apply,smul_apply,smul_apply,add_apply,smul_add]

theorem sub (h : Charged Q A r) (g : Charged Q B r) : Charged Q (A-B) r := by
  change Q*(A-B)-(A-B)*Q = _
  rw [mul_sub,sub_mul,sub_sub_sub_comm,h.eq,g.eq,scalar_sub]

theorem adjoint (h : Charged Q A r) (hq : Q.toLinearMap.IsSymmetric) :
    Charged Q (star A) (-r) := by
  have hs : star Q = Q := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hq
  have he := congrArg star h.eq
  rw [RotationSpectrum.Radius.star_minus,star_mul,star_mul,hs,
    RotationSpectrum.Radius.star_const,Complex.star_def,Complex.conj_ofReal] at he
  change Q*star A-star A*Q = _
  rw [Complex.ofReal_neg,RotationSpectrum.Spin.scalar_neg,←he,neg_sub]

theorem invariant (h : Charged Q A r) (hq : Q.toLinearMap.IsSymmetric) :
    Commute Q (star A*A) := by
  have hh := (h.adjoint hq).mul h
  rw [neg_add_cancel] at hh
  exact zero.mp hh

theorem fixed (h : Charged Q A r) (hq : Q.toLinearMap.IsSymmetric)
    (ha : ∀ T, Commute Q T → mean σ T = gibbs H T β) :
    prepared σ A = thermal H A β := prepared_fixed ha (h.invariant hq)

theorem translate (h : Charged Q A r) (hh : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    (t : ℝ) : Charged Q (Velocity.translate H A t) r := by
  have he := congrArg (fun X => Velocity.translate H X t) (show comm Q A = _ from h)
  rw [Velocity.translate_comm hh,Velocity.translate_unchanged hh hc,Velocity.translate_smul] at he
  exact he

end Charged
end Squeezing.Ward
