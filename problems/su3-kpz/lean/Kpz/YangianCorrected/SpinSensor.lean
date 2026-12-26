import Kpz.YangianCorrected.SpinParity
import Kpz.YangianCorrected.RotorWindow

/-!
# Reading a rotation through conjugation

A spin measurement may distinguish a matrix from its negative. If it
cannot, it is enough to recover the quadratic products on two windows
where the central sign is scalar.
-/

noncomputable section
open Matrix Finset Kpz.Profile Kpz.Setting
open scoped Kronecker IsMulCommutative
namespace Kpz.Yangian.Corrected
open Fundamental

namespace Spin
variable {ω : Type} [Fintype ω] [DecidableEq ω] {S : Triple (Matrix ω ω ℂ)}
  {C : Type*} [CommRing C] [Algebra ℂ C] {a : Block C}

omit [Algebra ℂ C] in
theorem sharp_det (h : a 0 0*a 1 1-a 0 1*a 1 0 = 1) :
    sharp a 0 0*sharp a 1 1-sharp a 0 1*sharp a 1 0 = 1 := by
  simp [sharp_apply,mul_comm (a 1 1),h]

omit [Algebra ℂ C] in
theorem sharp_inv (h : a 0 0*a 1 1-a 0 1*a 1 0 = 1) : a*sharp a = 1 ∧ sharp a*a = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,sharp_apply,Fin.sum_univ_two] <;> first | linear_combination h | ring

theorem Atlas.right (A : Atlas S) (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) :
    A.action a*A.action (sharp a) = 1 := by
  rw [A.action_mul ha _ (sharp_det ha),(sharp_inv ha).1,A.action_one]

theorem Atlas.left (A : Atlas S) (ha : a 0 0*a 1 1-a 0 1*a 1 0 = 1) :
    A.action (sharp a)*A.action a = 1 := by
  rw [A.action_mul (sharp_det ha) _ ha,(sharp_inv ha).2,A.action_one]

def readAt (A : Atlas S) (a : Block C) (D : Matrix ω ω ℂ) :=
  A.action (sharp a)*extend C D*A.action a

def Reads {ι : Type} (S : Triple (Matrix ω ω ℂ)) (D : ι → Matrix ω ω ℂ) (pairs : Bool) : Prop :=
  ∀ {B : Type 1} [CommRing B] [Algebra ℂ B] (A : Atlas S) (g : Block B) (R : Subalgebra ℂ B),
    g 0 0*g 1 1-g 0 1*g 1 0 = 1 →
    (∀ i x y, readAt A g (D i) x y ∈ R) →
    if pairs then ∀ i j k l, g i j*g k l ∈ R else ∀ i j, g i j ∈ R

end Spin

structure Sensor {ω ν : Type} [Fintype ω] [DecidableEq ω] [Fintype ν] [DecidableEq ν]
    (S : Triple (Matrix ω ω ℂ)) (T : Triple (Matrix ν ν ℂ)) where
  ι : Type
  [fin : Fintype ι]
  D : ι → Matrix ν ν ℂ
  detects : Spin.Reads T D false ∨ (∃ m n, Spin.Pure S m ∧ Spin.Pure T n ∧ Spin.Reads T D true)

attribute [instance] Sensor.fin

end Kpz.Yangian.Corrected
