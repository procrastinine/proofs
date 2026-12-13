module

public import Squeezing.GraphEnergyGaussianBalancePacketEdge

@[expose] public section

/-!
# Transporting a partial isometry to the next charge

Dividing the spin transition by its coefficient gives the next
partial isometry. At a missing endpoint the transition vanishes
and the construction continues by zero.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}


variable {A B R S U : Op N} {d : ℝ}

theorem fix_from_range (h : B*U*star U = U*star U) : B*U = U := by
  apply sub_eq_zero.mp
  apply mul_star_self_eq_zero.mp
  rw [star_sub,star_mul,mul_sub,←mul_assoc,sub_mul,h,sub_self,zero_mul,zero_sub,neg_zero]

theorem fixed_left (hu : U*star U = B) (hb : R*B = B) : R*U = U :=
  fix_from_range (by rw [mul_assoc,hu,hb])

theorem fixed_right (hu : star U*U = B) (hr : star R = R) (hb : R*B = B) : U*R = U := by
  have hh := fixed_left (U:=star U) (B:=B) (by rw [star_star,hu]) hb
  simpa only [star_mul,hr,star_star] using congrArg star hh

def advance (d : ℝ) (A U : Op N) := ((d:ℂ)⁻¹) • (A*U)

theorem step_isometry (hu : U*star U = B) (hb : B*B = B)
    (ha' : star A*R = B*star A)
    (h₁ : star A*A*B = (d:ℂ)^2 • B) (h₂ : A*star A*R = (d:ℂ)^2 • R)
    (hz : d=0 → R=0) :
    let V := advance d A U
    V*star V=R ∧ (0 < d → star V*V=star U*U) ∧
      A*U=(d:ℂ) • V ∧ star A*V=(d:ℂ) • U := by
  have hv : A*U*star (A*U) = (d:ℂ)^2 • R := by
    rw [star_mul,←mul_assoc,mul_assoc A U,hu,mul_assoc A B,←ha',←mul_assoc,h₂]
  have hw : star A*(A*U) = (d:ℂ)^2 • U := by
    have hh := congrArg (· * U) h₁
    simp only [mul_assoc,fixed_left hu hb,GibbsSymmetry.scalar_mul] at hh
    exact hh
  rcases eq_or_ne d 0 with hd|hd
  · have hr := hz hd
    rw [hr,coeff_zero] at hv
    have hh := mul_star_self_eq_zero.mp hv
    simp only [advance,hr,hh,hd,coeff_zero,zero_mul,mul_zero,Complex.ofReal_zero,
      zero_coeff,lt_self_iff_false,false_implies,and_self]
  have hc : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have he : (d:ℂ)⁻¹ * ((d:ℂ)⁻¹ * (d:ℂ)^2) = 1 := by field_simp
  have hs : star (A*U)*(A*U) = (d:ℂ)^2 • (star U*U) := by
    rw [star_mul,mul_assoc,hw,GibbsSymmetry.mul_scalar]
  dsimp only [advance]
  rw [star_const,Complex.star_def,map_inv₀,Complex.conj_ofReal]
  refine ⟨?_,fun _ => ?_,?_,?_⟩
  · rw [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,hv,smul_smul _ _ R,
      smul_smul,he,one_coeff]
  · rw [GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,hs,smul_smul _ _ (star U*U),
      smul_smul,he,one_coeff]
  · rw [smul_smul,mul_inv_cancel₀ hc,one_coeff]
  rw [GibbsSymmetry.mul_scalar,hw,smul_smul,sq,inv_mul_cancel_left₀ hc]

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
