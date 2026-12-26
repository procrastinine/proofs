import Kpz.YangianCorrected.SpinSensor
import Kpz.YangianCorrected.RotorVector

/-!
# Rotation of a scalar combination

If a block commutes with total spin, rotating the physical spin
backwards conjugates the two by two matrix by the fundamental rotation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile
open Kpz.Profile.Scatter (hs_smul hs_mul_left hs_mul_right hs_adjoint hs_sub)
open scoped Matrix.Norms.L2Operator Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental Strings
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Spin
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S : Triple (Mat ω)}
  {C : Type*} [CommRing C] [Algebra ℂ C] {a : Block C} (A : Atlas S)
  {X : Block (Mat ω)}

theorem scalar_action (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1)
    (hx : Scalar S X) (i l : Fin 2) :
    (∑ k, a k l • (extend C (X i k)*A.action a)) =
      ∑ k, a i k • (A.action a*extend C (X k l)) := by
  have h := (Pointer.doublet.pair A).natural (Pointer.doublet.pair A) ha hx
  rw [Atlas.pair_action,Pointer.doublet_action] at h
  ext x y
  have he := congrFun (congrFun h (i,x)) (l,y)
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [Matrix.sum_apply,Matrix.sum_apply]
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply,Matrix.mul_apply,Finset.smul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [smul_eq_mul,kronecker_apply,Matrix.map_apply,couple,Matrix.of_apply]
    ring
  · refine sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply,Matrix.mul_apply,Finset.smul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [smul_eq_mul,kronecker_apply,Matrix.map_apply,couple,Matrix.of_apply]
    ring

theorem scalar_slide (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1)
    (hx : Scalar S X) (i l : Fin 2) :
    (∑ k, a k l • readAt A a (X i k)) = ∑ k, a i k • extend C (X k l) := by
  have h := congrArg (A.action (sharp a)*·) (scalar_action A ha hx i l)
  rw [Matrix.mul_sum,Matrix.mul_sum] at h
  simp only [Matrix.mul_smul,← Matrix.mul_assoc,A.left ha,Matrix.one_mul] at h
  exact h

theorem scalar_read (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1)
    (hx : Scalar S X) (i j : Fin 2) :
    readAt A a (X i j) = ∑ k, ∑ l, (a i k*sharp a l j) • extend C (X k l) := by
  have hh (k : Fin 2) : ∑ l, a k l*sharp a l j = if k = j then 1 else 0 := by
    rw [← Matrix.mul_apply,(sharp_inv ha).1,Matrix.one_apply]
  calc _ = ∑ k, (∑ l, a k l*sharp a l j) • readAt A a (X i k) := by simp [hh]
    _ = ∑ l, sharp a l j • (∑ k, a k l • readAt A a (X i k)) := by
      simp only [Finset.sum_smul,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by rw [mul_comm]
    _ = _ := by
      simp only [scalar_slide A ha hx,Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_comm]

end Spin
end Kpz.Yangian.Corrected
