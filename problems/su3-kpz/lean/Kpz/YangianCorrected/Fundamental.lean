import Kpz.YangianCorrected.Coproduct
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The fundamental rank-one intertwiner

We use two-by-two matrices over the physical observable algebra.
The level-one action on the physical system is doubled, as is the
auxiliary spectral parameter. In this convention the relevant shifted
copy of the auxiliary matrix is displaced by two.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


abbrev Block (A : Type*) := Matrix (Fin 2) (Fin 2) A

def scalar (a : A) : Block A := !![a,0;0,a]

def tr (X : Block A) := X 0 0 + X 1 1

def sharp (X : Block A) : Block A := scalar (tr X) - X

def T : Triple (Block A)
  | e => !![0,1;0,0]
  | f => !![0,0;1,0]
  | h => !![1,0;0,-1]

def lift (q : Triple A) : Triple (Block A) := fun a => scalar (q a)

def total (q : Triple A) := T + lift q

def plus (q j : Triple A) := lift j + twist T (lift q)

def minus (q j : Triple A) := lift j - twist T (lift q)

omit [Ring A] in
theorem eq (X : Block A) : X = !![X 0 0,X 0 1;X 1 0,X 1 1] := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

theorem scalar_mul (x : A) (M : Block A) (i j : Fin 2) :
    (scalar x * M) i j = x * M i j := by
  fin_cases i <;> simp [scalar,Matrix.mul_apply,Fin.sum_univ_two]

theorem mul_scalar (x : A) (M : Block A) (i j : Fin 2) :
    (M * scalar x) i j = M i j * x := by
  fin_cases j <;> simp [scalar,Matrix.mul_apply,Fin.sum_univ_two]

theorem sharp_apply (X : Block A) :
    sharp X = !![X 1 1,-X 0 1;-X 1 0,X 0 0] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [sharp,scalar,tr]

theorem spin : Spin (T : Triple (Block A)) := by
  constructor <;> simp only [two_mul,Ring.lie_def] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [T,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply] <;> simp <;> abel

theorem separate (q : Triple A) : Apart T (lift q) := by
  intro a b
  ext i j
  simp only [Ring.lie_def,Matrix.sub_apply,lift,scalar_mul,mul_scalar]
  cases a <;> fin_cases i <;> fin_cases j <;> simp [T]

theorem trace_scalar (x : A) : tr (scalar x) = 2*x := by simp [scalar,tr,two_mul]

theorem central {M : Block A} (h : ∀ a, ⁅T (A:=A) a,M⁆ = 0) : M = scalar (M 0 0) := by
  have h₁ := congrArg (fun X : Block A => X 0 0) (h e)
  have h₂ := congrArg (fun X : Block A => X 0 0) (h f)
  have h₃ := congrArg (fun X : Block A => X 0 1) (h e)
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,T] at h₁ h₂ h₃
  simp [sub_eq_zero] at h₁ h₂ h₃
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalar,h₁,h₂,h₃]

theorem tr_T_commute (M : Block A) (a : Axis) : tr ⁅T (A:=A) a,M⁆ = 0 := by
  simp only [tr,Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  cases a <;> simp [T]

theorem scalar_lie (a b : A) : ⁅scalar a,scalar b⁆ = scalar ⁅a,b⁆ := by
  ext i j
  rw [Ring.lie_def,Matrix.sub_apply,scalar_mul,mul_scalar]
  fin_cases i <;> fin_cases j <;> simp [scalar,Ring.lie_def]

theorem scalar_comm (x : A) (M : Block A) (i j : Fin 2) :
    ⁅scalar x,M⁆ i j = ⁅x,M i j⁆ := by
  rw [Ring.lie_def,Matrix.sub_apply,scalar_mul,mul_scalar,Ring.lie_def]

theorem e_lie (M : Block A) : ⁅T (A:=A) e,M⁆ =
    !![M 1 0,M 1 1-M 0 0;0,-M 1 0] := by
  ext i j
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [T]

theorem f_lie (M : Block A) : ⁅T (A:=A) f,M⁆ =
    !![-M 0 1,0;M 0 0-M 1 1,M 0 1] := by
  ext i j
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [T]

theorem h_lie (M : Block A) : ⁅T (A:=A) h,M⁆ =
    !![0,2*(M 0 1);-(2*(M 1 0)),0] := by
  ext i j
  simp only [Ring.lie_def,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [T,two_mul]
  abel

theorem total_comm (q : Triple A) (M : Block A) (a : Axis) (i j : Fin 2) :
    ⁅total q a,M⁆ i j = ⁅T (A:=A) a,M⁆ i j + ⁅q a,M i j⁆ := by
  rw [total,Pi.add_apply,add_lie,Matrix.add_apply,lift,scalar_comm]

theorem tr_total (q : Triple A) (M : Block A) (a : Axis) :
    tr ⁅total q a,M⁆ = ⁅q a,tr M⁆ := by
  have ht := tr_T_commute M a
  unfold tr at *
  rw [total_comm,total_comm,lie_add]
  exact (show _ = (⁅T (A:=A) a,M⁆ 0 0+⁅T (A:=A) a,M⁆ 1 1) +
    (⁅q a,M 0 0⁆ + ⁅q a,M 1 1⁆) by abel).trans (by rw [ht,zero_add])

def scale (d : A) : Triple (Block A) := fun i => scalar d * T i

def Invariant (q : Triple A) (M : Block A) := ∀ i, ⁅total q i,M⁆ = 0

theorem invariant_scalar {q : Triple A} {x : A} (hx : ∀ i, ⁅q i,x⁆ = 0) :
    Invariant q (scalar x) := by
  intro i
  have hh : ⁅T (A:=A) i,scalar x⁆ = 0 := separate (fun _ => x) i i
  rw [total,Pi.add_apply,add_lie,hh,lift,scalar_lie,hx,zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Fundamental
end Kpz.Yangian.Corrected
