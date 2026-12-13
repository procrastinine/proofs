module

public import Squeezing.VelocityCrossLimit

@[expose] public section

/-!
# A telescoping identity for the corrected spin

Write A for the spin normalized by its ordered radius, so that A* A
concentrates at one. The error in the tangential approximation to the
corrected increment consists of two radial errors and one crossed product.
The identity is valid before any estimate and for zero time as well.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius

variable {N : ℕ} {H A Q : Op N} {R t : ℝ}

theorem translate_correct (h : H.toLinearMap.IsSymmetric) (A : Op N) (t : ℝ) :
    translate H (correct A) t = correct (translate H A t) := by
  have ha (X Y : Op N) : translate H (X+Y) t = translate H X t + translate H Y t := by
    rw [translate,mul_add,add_mul,translate,translate]
  rw [correct,translate_mul h,factor,ha,translate_one h,translate_smul,translate_sub,
    translate_one h,translate_mul h,translate_star,correct,factor]

def tangentError (H A : Op N) (R t : ℝ) :=
  jump H (correct A) R t -
    (2:ℂ)⁻¹ • (jump H A R t + star (jump H A R t) * A^2)

theorem tangent_algebra (A B : Op N) (z : ℂ) :
    z • (correct B-correct A) -
      (2:ℂ)⁻¹ • (z • (B-A) + ((-z) • (star B-star A)) * A^2) =
    (2:ℂ)⁻¹ • ((z • (B-A)) * (1-star A*A) + (1-B*star B) * (z • (B-A)) +
      (B*((-z) • (star B-star A))-((-z) • (star B-star A))*A)*A) := by
  simp only [correct,factor,sq,mul_add,mul_sub,sub_mul,mul_one,one_mul,
    smul_left,smul_right,mul_assoc]
  module

theorem tangent_identity (h : H.toLinearMap.IsSymmetric) (A : Op N) (R t : ℝ) :
    let B := translate H A t
    let G := jump H A R t
    tangentError H A R t =
      (2:ℂ)⁻¹ • (G*(1-star A*A) + (1-B*star B)*G + (B*star G-star G*A)*A) := by
  dsimp only [tangentError]
  have hg : star (jump H A R t) =
      -(-Complex.I*((R/t:ℝ):ℂ)) • (star (translate H A t)-star A) := by
    rw [jump_star,jump_formula,Spin.scalar_neg,translate_star]
  rw [hg,jump_formula,jump_formula,translate_correct h]
  exact tangent_algebra _ _ _

theorem charged_correct (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1) :
    Charged Q (correct A) 1 := by
  have hz := Charged.zero.mpr (ha.invariant hq)
  have hf := (Charged.identity Q).add (((Charged.identity Q).sub hz).smul (2:ℂ)⁻¹)
  simpa only [add_zero] using! ha.mul hf

theorem tangent_charge (h : H.toLinearMap.IsSymmetric) (hc : Commute H Q)
    (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1) :
    Charged Q (tangentError H A R t) 1 := by
  have hg := jump_charge (R:=R) (t:=t) h hc ha
  have hz : Charged Q (star (jump H A R t) * A^2) 1 := by
    rw [sq]
    convert! (hg.adjoint hq).mul (ha.mul ha) using 1
    norm_num
  exact (jump_charge h hc (charged_correct hq ha)).sub ((hg.add hz).smul _)

end Squeezing.Velocity
