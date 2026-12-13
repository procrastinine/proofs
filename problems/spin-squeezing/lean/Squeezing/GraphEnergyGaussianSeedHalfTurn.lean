module

public import Squeezing.GraphEnergyGaussianSeedCentered
public import Squeezing.DiffuseParity

@[expose] public section

/-!
# Centering a phase reference by a half turn

Suppose a unitary involution preserves the Hamiltonian and x spin and
reverses the y and z spins. An equal mixture of a sample and its image
under this involution has vanishing transverse means. Its invariant
observables still have their Gibbs expectations.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open MixedNoise
variable {N : ℕ}


structure HalfTurn (F : Op N) : Prop where
  self : star F = F
  square : F*F = 1
  x : Commute F (jx N)
  y : jy N * F = -(F * jy N)
  z : jz N * F = -(F * jz N)

def balanced (F ρ : Op N) := ((1/2:ℝ):ℂ) • (ρ + evolve F ρ)

namespace HalfTurn
variable {F A ρ H : Op N} (r : HalfTurn F)

theorem physical (N : ℕ) : HalfTurn (DiffuseSpin.reflect N) := by
  open Parity in
    have he : star (DiffuseSpin.reflect N) = DiffuseSpin.reflect N := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro v w
      have hh := (allX N).inner_map_map v (allX N w)
      rw [FieldGround.allX_twice] at hh
      exact hh
    refine ⟨he,ContinuousLinearMap.ext FieldGround.allX_twice,
      ContinuousLinearMap.ext FieldGround.allX_jx,?_,?_⟩
    · apply ContinuousLinearMap.ext
      intro v
      change jy N (allX N v) = -allX N (jy N v)
      rw [jy,allX_transverse,neg_neg]
    apply ContinuousLinearMap.ext
    intro v
    change jz N (allX N v) = -allX N (jz N v)
    rw [←PathQuench.transverse_z,allX_transverse,neg_neg]

theorem positive (F : Op N) (h : 0 ≤ ρ) : 0 ≤ balanced F ρ := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (add_nonneg h (after_positive h F))
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) hp.isSymmetric,fun v => ?_⟩
  change 0 ≤ (inner ℂ (((1/2:ℝ):ℂ) • (ρ+evolve F ρ) v) v).re
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]
  exact mul_nonneg (by norm_num) (hp.re_inner_nonneg_left _)

include r

theorem unit : F ∈ unitary (Op N) := by
  exact Unitary.mem_iff.mpr (by rw [r.self,r.square];exact ⟨rfl,rfl⟩)

theorem trace (ht : basisTrace ρ = 1) : basisTrace (balanced F ρ) = 1 := by
  rw [balanced,trace_smul,trace_add,ht,after_trace ht r.unit]
  norm_num

theorem commute (ρ : Op N) : Commute F (balanced F ρ) := by
  unfold balanced
  apply Commute.symm
  apply HybridQuench.commute_scalar
  apply Commute.symm
  rw [evolve,r.self]
  change F*(ρ+F*ρ*F) = (ρ+F*ρ*F)*F
  rw [mul_add,add_mul,←mul_assoc,←mul_assoc,r.square,one_mul,mul_assoc (F*ρ),
    r.square,mul_one,add_comm]

theorem odd (h : Commute F ρ) (ha : A*F = -(F*A)) : mean ρ A = 0 := by
  rw [mean,cyclic,GraphEnergy.MeanField.trace_anti r.square ha h,Complex.zero_re]

theorem mixture (ρ A : Op N) :
    mean (balanced F ρ) A = (mean ρ A + mean ρ (F*A*F))/2 := by
  have he : basisTrace (evolve F ρ * A) = basisTrace (ρ * (F*A*F)) := by
    rw [evolve,r.self]
    simp only [mul_assoc]
    rw [cyclic]
    simp only [mul_assoc]
  rw [mean,balanced,scalar_mul,trace_smul,add_mul,trace_add,he,
    Complex.re_ofReal_mul,Complex.add_re,mean,mean]
  ring

theorem even (ρ : Op N) (ha : Commute F A) : mean (balanced F ρ) A = mean ρ A := by
  rw [r.mixture,ha.eq,mul_assoc,r.square,mul_one]
  ring

theorem reflected (ha : Commute (jz N) A) : Commute (jz N) (F*A*F) := by
  change jz N*(F*A*F) = F*A*F*jz N
  calc
    _ = jz N*F*(A*F) := by simp only [mul_assoc]
    _ = -(F*(jz N*A)*F) := by rw [r.z,neg_mul (F*jz N) (A*F)];simp only [mul_assoc]
    _ = -(F*A*(jz N*F)) := by rw [ha.eq];simp only [mul_assoc]
    _ = _ := by rw [r.z,mul_neg (F*A) (F*jz N),neg_neg,mul_assoc (F*A)]

theorem fixed (h : H.toLinearMap.IsSymmetric) (hf : Commute F H) {β : ℝ}
    (hw : ∀ T, Commute (jz N) T → mean ρ T = gibbs H T β)
    (ha : Commute (jz N) A) : mean (balanced F ρ) A = gibbs H A β := by
  have hv := root_commutes hf.symm β
  have hb : Commute (base H β) F := hv.mul_left hv
  have hh : basisTrace (base H β * (F*A*F)) = basisTrace (base H β * A) := by
    rw [←mul_assoc,←mul_assoc,hb.eq,mul_assoc F (base H β),mul_assoc F _ F,
      cyclic F,mul_assoc _ F F,r.square,mul_one]
  rw [r.mixture,hw _ ha,hw _ (r.reflected ha),←base_mean h,←base_mean h,mean,mean,hh]
  ring

end HalfTurn


end Squeezing.Velocity.Pointer.Seed
