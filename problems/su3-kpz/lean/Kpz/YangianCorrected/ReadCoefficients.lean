import Kpz.YangianCorrected.ReadScalar
import Kpz.YangianCorrected.RotorSpin

/-!
# Recovering the entries of the adjoint rotation

Commuting twice with the third spin component separates the raising
and lowering operators. A nonzero entry of each then gives its
coefficient in any algebra containing the rotated spin.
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
variable {ω : Type} {C : Type*} [CommRing C] [Algebra ℂ C]
  {R : Subalgebra ℂ C}

def Inside {ν : Type} (R : Subalgebra ℂ C) (X : Matrix ω ν C) : Prop := ∀ i j, X i j ∈ R

namespace Inside
variable {X Y : Matrix ω ω C}

theorem const {ν : Type} (X : Matrix ω ν ℂ) : Inside R (extend C X) := fun i j => R.algebraMap_mem (X i j)

theorem add (hx : Inside R X) (hy : Inside R Y) : Inside R (X+Y) :=
  fun i j => R.add_mem (hx i j) (hy i j)

theorem sub (hx : Inside R X) (hy : Inside R Y) : Inside R (X-Y) :=
  fun i j => R.sub_mem (hx i j) (hy i j)

theorem mul {κ ν : Type} [Fintype κ] {X : Matrix ω κ C} {Y : Matrix κ ν C}
    (hx : Inside R X) (hy : Inside R Y) : Inside R (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact R.sum_mem fun k _ => R.mul_mem (hx i k) (hy k j)

theorem bracket [Fintype ω] (hx : Inside R X) (hy : Inside R Y) : Inside R ⁅X,Y⁆ :=
  (hx.mul hy).sub (hy.mul hx)

theorem half (hx : Inside R (X+X)) : Inside R X := by
  have h₁ : ((2:ℂ)⁻¹) • (X+X) = X := by rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [← h₁]
  exact fun i j => R.smul_mem (hx i j) _

theorem coefficient {ν : Type} {z : C} {D : Matrix ω ν ℂ} (h : Inside R (z • extend C D)) (hd : D ≠ 0) : z ∈ R := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change D i j ≠ 0 at hj
  have ht := R.mul_mem (h i j) (R.algebraMap_mem (D i j)⁻¹)
  rw [Matrix.smul_apply,smul_eq_mul,extend,Matrix.map_apply,mul_assoc,← map_mul,mul_inv_cancel₀ hj,map_one,mul_one] at ht
  exact ht

end Inside

variable [Fintype ω] [DecidableEq ω]

theorem extend_lie (X Y : Mat ω) :
    ⁅extend C X,extend C Y⁆ = extend C ⁅X,Y⁆ := by
  rw [Ring.lie_def,Ring.lie_def,← extend_mul,← extend_mul]
  ext i j
  simp only [extend,Matrix.map_apply,Matrix.sub_apply,map_sub]

/-- Resolve the three independent coefficients of a rotated spin. -/
theorem read_three {D E F : Mat ω} (hd : D ≠ 0) (he : E ≠ 0) (hf : F ≠ 0)
    (hde : ⁅D,E⁆ = -E) (hdf : ⁅D,F⁆ = F) {a b c : C}
    (hx : Inside R (a • extend C D+b • extend C E+c • extend C F)) :
    a ∈ R ∧ b ∈ R ∧ c ∈ R := by
  have h₁ := (Inside.const D).bracket hx
  simp only [lie_add,lie_smul,lie_self,smul_zero,zero_add,extend_lie,hde,hdf] at h₁
  have hn : extend C (-E) = -extend C E := by ext; simp
  rw [hn,smul_neg] at h₁
  have h₂ := (Inside.const D).bracket h₁
  simp only [lie_add,lie_neg,lie_smul,extend_lie,hde,hdf,hn,smul_neg,neg_neg] at h₂
  have hb := h₂.sub h₁
  have hc := h₂.add h₁
  rw [show b • extend C E+c • extend C F-(-(b • extend C E)+c • extend C F) =
    b • extend C E+b • extend C E by abel] at hb
  rw [show b • extend C E+c • extend C F+(-(b • extend C E)+c • extend C F) =
    c • extend C F+c • extend C F by abel] at hc
  have ha := hx.sub h₂
  rw [add_assoc,add_sub_cancel_right] at ha
  exact ⟨ha.coefficient hd,hb.half.coefficient he,hc.half.coefficient hf⟩

end Spin
end Kpz.Yangian.Corrected
