module

public import Quench.Three.Characters.FourCorner
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FinCases

/-!
# Separating four phases

The proof uses only distinctness, the determinant, exclusion of
sixth roots and the absence of an opposite pair. A Laurent polynomial
of degrees minus one through one separates two prescribed phases
from the other two.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

abbrev Index := Fin 4

def Four (i j k l : Index) :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

instance (i j k l : Index) : Decidable (Four i j k l) := by
  unfold Four
  infer_instance

theorem complete_pair : ∀ i j : Index, i ≠ j → ∃ k l, Four i j k l := by decide

variable {K : Type*} [Field K] {i j k l : Index}

theorem Four.prod (h : Four i j k l) (z : Index → K) :
    ∏ a, z a = z i * z j * z k * z l := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hu : ({i,j,k,l} : Finset Index) = univ := by
    apply eq_univ_of_card
    simp [h₁,h₂,h₃,h₄,h₅,h₆,Index]
  rw [← hu]
  simp [h₁,h₂,h₃,h₄,h₅,h₆,mul_assoc]

theorem Four.sum {A : Type*} [AddCommMonoid A] (h : Four i j k l) (z : Index → A) :
    ∑ a, z a = z i + z j + z k + z l := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hu : ({i,j,k,l} : Finset Index) = univ := by
    apply eq_univ_of_card
    simp [h₁,h₂,h₃,h₄,h₅,h₆,Index]
  rw [← hu]
  simp [h₁,h₂,h₃,h₄,h₅,h₆,add_assoc]

structure Phases (K : Type*) [Field K] where
  z : Index → K
  ne : ∀ i, z i ≠ 0
  inj : Function.Injective z
  prod : ∏ i, z i = 1
  pair : ∀ i j, i ≠ j → z i*z j ≠ -1
  sixth : ∀ i, z i^6 ≠ 1

namespace Phases

variable (R : Phases K)

def mask (k l i : Index) :=
  R.z i - (R.z k + R.z l) + R.z k * R.z l * (R.z i)⁻¹

def coefficient (k l i j : Index) :=
  (R.z i)⁻¹ * (R.z j)⁻¹ + R.z k * R.z l * (R.z i * R.z j)

theorem mask_factor (k l i : Index) :
    R.mask k l i = (R.z i-R.z k)*(R.z i-R.z l)/R.z i := by
  unfold mask
  field_simp [R.ne i]
  ring

theorem mask_ne (h : i ≠ k) (h' : i ≠ l) : R.mask k l i ≠ 0 := by
  rw [R.mask_factor]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (R.inj.ne h))
    (sub_ne_zero.mpr (R.inj.ne h'))) (R.ne i)

theorem mask_zero (k l : Index) : R.mask k l k = 0 ∧ R.mask k l l = 0 := by
  simp [mask_factor]

theorem coefficient_ne (h : Four i j k l) :
    2*R.coefficient k l i j - R.coefficient k l i i + -R.coefficient k l j j ≠ 0 := by
  have hp := (h.prod R.z).symm.trans R.prod
  have hp' : R.z k * R.z l = (R.z i*R.z j)⁻¹ := by
    apply mul_left_cancel₀ (mul_ne_zero (R.ne i) (R.ne j))
    rw [mul_inv_cancel₀ (mul_ne_zero (R.ne i) (R.ne j)),← mul_assoc,hp]
  have hv : R.z i*R.z j+1 ≠ 0 := by
    exact fun he => R.pair i j h.1 (eq_neg_of_add_eq_zero_left he)
  have hd := sub_ne_zero.mpr (R.inj.ne h.1)
  have he : 2*R.coefficient k l i j - R.coefficient k l i i + -R.coefficient k l j j =
      -((R.z i-R.z j)^2*(R.z i*R.z j+1))/(R.z i*R.z j)^2 := by
    unfold coefficient
    rw [hp']
    field_simp [R.ne i,R.ne j]
    ring
  rw [he]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hd) hv))
    (pow_ne_zero 2 (mul_ne_zero (R.ne i) (R.ne j)))

end Phases

end Quench.Potts.FourPhase
end
