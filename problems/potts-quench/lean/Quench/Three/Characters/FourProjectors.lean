module

public import Quench.Three.Characters.FourUnits
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Spectral projections for a quartic relation

Lagrange interpolation splits an element of any unital algebra
annihilated by the phase polynomial. The resulting projections also
give an explicit inverse to that element.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

open Polynomial

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {i j : Index} {R : Phases K} {T : A}

namespace Phases

def polynomial (R : Phases K) : K[X] := ∏ i, (X-C (R.z i))

def projector (R : Phases K) (T : A) (i : Index) : A :=
  aeval T (Lagrange.basis univ R.z i)

theorem projector_sum (R : Phases K) (T : A) : ∑ i, R.projector T i = 1 := by
  unfold projector
  rw [← map_sum,Lagrange.sum_basis R.inj.injOn univ_nonempty,map_one]

theorem projector_comm (R : Phases K) (T : A) (i : Index) :
    R.projector T i * T = T * R.projector T i := by
  have h := congrArg (aeval T) (mul_comm (Lagrange.basis univ R.z i) X)
  rw [map_mul,map_mul,aeval_X] at h
  exact h

theorem projector_left (h : aeval T R.polynomial = 0) (i : Index) :
    T * R.projector T i = R.z i • R.projector T i := by
  have he : (X-C (R.z i))*Lagrange.basis univ R.z i =
      C (Lagrange.nodalWeight univ R.z i) * R.polynomial := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,prod_mul_distrib,Lagrange.nodalWeight,
      map_prod,polynomial]
    rw [mul_left_comm,Finset.mul_prod_erase _ (fun a => X-C (R.z a)) (mem_univ i)]
  have hu := congrArg (aeval T) he
  rw [map_mul,map_mul,h,mul_zero,map_sub,aeval_X,aeval_C,sub_mul,← Algebra.smul_def] at hu
  exact sub_eq_zero.mp hu

theorem projector_right (h : aeval T R.polynomial = 0) (i : Index) :
    R.projector T i * T = R.z i • R.projector T i := by
  rw [R.projector_comm,R.projector_left h]

theorem projector_orthogonal (h : aeval T R.polynomial = 0) (hne : i ≠ j) :
    R.projector T i * R.projector T j = 0 := by
  have he := mul_assoc (R.projector T i) T (R.projector T j)
  rw [R.projector_left h,R.projector_right h,smul_mul_assoc,mul_smul_comm] at he
  apply scalar_cancel (sub_ne_zero.mpr (R.inj.ne hne))
  rw [sub_smul,he,sub_self,smul_zero]

theorem projector_idem (h : aeval T R.polynomial = 0) (i : Index) :
    R.projector T i * R.projector T i = R.projector T i := by
  have he := congrArg (R.projector T i * ·) (R.projector_sum T)
  rw [Finset.mul_sum,mul_one,Finset.sum_eq_single i] at he
  · exact he
  · exact fun j _ hj => R.projector_orthogonal h hj.symm
  simp

def inverse (R : Phases K) (T : A) := ∑ i, (R.z i)⁻¹ • R.projector T i

theorem inverse_right (h : aeval T R.polynomial = 0) :
    T * R.inverse T = 1 := by
  simp only [inverse,Finset.mul_sum,mul_smul_comm,R.projector_left h,inv_smul_smul₀ (R.ne _),
    projector_sum]

theorem inverse_left (h : aeval T R.polynomial = 0) :
    R.inverse T * T = 1 := by
  simp only [inverse,Finset.sum_mul,smul_mul_assoc,R.projector_right h,inv_smul_smul₀ (R.ne _),
    projector_sum]

theorem inverse_projector (h : aeval T R.polynomial = 0) (i : Index) :
    R.inverse T * R.projector T i = (R.z i)⁻¹ • R.projector T i := by
  have hu := congrArg (· * R.projector T i) (R.inverse_left h)
  rw [mul_assoc,R.projector_left h,mul_smul_comm,one_mul] at hu
  exact (inv_smul_smul₀ (R.ne i) _).symm.trans (congrArg ((R.z i)⁻¹ • ·) hu)

theorem projector_inverse (h : aeval T R.polynomial = 0) (i : Index) :
    R.projector T i * R.inverse T = (R.z i)⁻¹ • R.projector T i := by
  have hu := congrArg (R.projector T i * ·) (R.inverse_right h)
  rw [← mul_assoc,R.projector_right h,smul_mul_assoc,mul_one] at hu
  exact (inv_smul_smul₀ (R.ne i) _).symm.trans (congrArg ((R.z i)⁻¹ • ·) hu)

end Phases

end Quench.Potts.FourPhase
end
