module

public import Squeezing.GraphEnergyTorqueHarmonic
public import Squeezing.AuxiliaryBlockRotation
public import Squeezing.VelocityPath

@[expose] public section

/-!
# Differentiating a second angular harmonic by finite rotation

For an observable whose third commutator equals four times the first,
the derivative at zero equals the difference of rotations by opposite
angles of magnitude π/4. This passes a rotation-invariant quadratic
form estimate to the commutator without a factor of the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open Velocity Mixed
open Complex (I)

variable {N : ℕ} {D E : Op N} {a : ℂ}

theorem rotate_add (D E F : Op N) (t : ℝ) :
    translate D (E+F) t = translate D E t + translate D F t := by
  rw [translate,mul_add,add_mul,translate,translate]

theorem rotate_eigen (h : D.toLinearMap.IsSymmetric) (he : ad D E = a • E) (t : ℝ) :
    translate D E t = (I*(t:ℂ)*a).exp • E := by
  have he' : E*D-D*E = (-a) • E := by
    rw [←neg_sub,←ad_eq,he,neg_smul a E]
  have hm : E * propagator D t = (I*(t:ℂ)*a).exp • (propagator D t * E) := by
    have hh := AuxiliaryBlock.shifted he' (-I*(t:ℂ))
    rw [show -I*(t:ℂ)*(-a) = I*(t:ℂ)*a by ring] at hh
    exact hh
  rw [translate,mul_assoc,hm,GibbsSymmetry.mul_scalar,←mul_assoc,(propagator_unitary h t).1,one_mul]

theorem rotate_plus (h : D.toLinearMap.IsSymmetric) (he : ad D E = (2:ℂ) • E) :
    translate D E (Real.pi/4) = I • E ∧ translate D E (-(Real.pi/4)) = (-I) • E := by
  have hp : I*((Real.pi/4:ℝ):ℂ)*2 = (Real.pi:ℂ)/2*I := by push_cast; ring
  have hm : I*((-(Real.pi/4):ℝ):ℂ)*2 = -(Real.pi:ℂ)/2*I := by push_cast; ring
  rw [rotate_eigen h he,rotate_eigen h he,hp,hm,Complex.exp_pi_div_two_mul_I,
    Complex.exp_neg_pi_div_two_mul_I]
  exact ⟨rfl,rfl⟩

theorem rotate_minus (h : D.toLinearMap.IsSymmetric) (he : ad D E = (-2:ℂ) • E) :
    translate D E (Real.pi/4) = (-I) • E ∧ translate D E (-(Real.pi/4)) = I • E := by
  have hp : I*((Real.pi/4:ℝ):ℂ)*(-2) = -(Real.pi:ℂ)/2*I := by push_cast; ring
  have hm : I*((-(Real.pi/4):ℝ):ℂ)*(-2) = (Real.pi:ℂ)/2*I := by push_cast; ring
  rw [rotate_eigen h he,rotate_eigen h he,hp,hm,Complex.exp_pi_div_two_mul_I,
    Complex.exp_neg_pi_div_two_mul_I]
  exact ⟨rfl,rfl⟩

theorem Harmonic.rotate (ha : Harmonic D E) (h : D.toLinearMap.IsSymmetric) :
    torque D E = translate D E (Real.pi/4) - translate D E (-(Real.pi/4)) := by
  let P := ad D (ad D E) + (2:ℂ) • ad D E
  let M := ad D (ad D E) - (2:ℂ) • ad D E
  let K := (4:ℂ) • E - ad D (ad D E)
  have hp : ad D P = (2:ℂ) • P := by
    rw [show P = ad D (ad D E) + (2:ℂ) • ad D E from rfl,map_add,map_smul,ha]
    module
  have hm : ad D M = (-2:ℂ) • M := by
    rw [show M = ad D (ad D E) - (2:ℂ) • ad D E from rfl,map_sub,map_smul,ha]
    module
  have hk : Commute D K := by
    have he : ad D K = 0 := by
      unfold K
      rw [map_sub,map_smul,ha,sub_self]
    exact sub_eq_zero.mp he
  obtain ⟨hp₁,hp₂⟩ := rotate_plus h hp
  obtain ⟨hm₁,hm₂⟩ := rotate_minus h hm
  have hh (t : ℝ) : translate D E t =
      (1/8:ℂ) • (translate D P t + translate D M t) + (1/4:ℂ) • K := by
    have he : E = (1/8:ℂ) • (P+M) + (1/4:ℂ) • K := by
      unfold P M K
      module
    rw [he,rotate_add,translate_smul,translate_smul,rotate_add,translate_unchanged h hk]
  rw [hh,hh (-(Real.pi/4)),hp₁,hp₂,hm₁,hm₂]
  change I • ad D E = _
  unfold P M
  module

end Squeezing.GraphEnergy
