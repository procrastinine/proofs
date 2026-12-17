import Kpz.YangianCorrected.CoefficientMap

/-!
# The two fundamental spins

The permutation of the auxiliary doublets encodes the cross product.
We keep the identities under an arbitrary embedding of the first doublet,
so a second formal parameter can subsequently be adjoined.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

variable {B : Type*} [Ring B]

def swap : Block (Block A) := Matrix.of fun i j => Matrix.single j i 1

theorem swap_apply (i j k l : Fin 2) :
    swap (A:=A) i j k l = if j=k ∧ i=l then 1 else 0 := by
  simp [swap,Matrix.single_apply]

structure Exchange (p : Triple A) (P : Block A) : Prop where
  square : P*P = 1
  trace : tr P = 1
  invariant : Invariant p P
  cross : ∀ i, ⁅T (A:=A) i,P⁆ = twist T (lift p) i

theorem swap_spin (i : Axis) : T i * swap (A:=A) = swap * lift T i := by
  ext a b k l
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply]
  cases i <;> fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;>
    simp [swap_apply,lift,T,scalar]

theorem swap_square : (swap (A:=A)) * swap = 1 := by
  ext a b k l
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply]
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;>
    simp [swap_apply]

theorem swap_inv : Invariant (T (A:=A)) swap := by
  intro i
  have hx : lift T i * swap (A:=A) = swap * T i := by
    calc
      _ = (swap * swap) * (lift T i * swap) := by rw [swap_square,one_mul]
      _ = swap * (swap * lift T i) * swap := by simp only [mul_assoc]
      _ = swap * T i := by rw [← swap_spin,mul_assoc,mul_assoc,swap_square,mul_one]
  rw [total,Pi.add_apply,Ring.lie_def,add_mul,mul_add,hx,swap_spin,add_comm,sub_self]

theorem swap_cross (i : Axis) : ⁅T (A:=Block A) i,swap (A:=A)⁆ = twist T (lift (T (A:=A))) i := by
  ext a b k l
  rw [Ring.lie_def,swap_spin]
  cases i <;> simp only [twist,two_mul] <;> simp only [lift,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,Fin.sum_univ_two] <;>
    fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases l <;>
    simp [T,scalar,swap_apply]
  abel

theorem swap_exchange : Exchange (T (A:=A)) swap := by
  refine ⟨swap_square,?_,swap_inv,swap_cross⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tr,swap_apply]

variable [Algebra ℂ A] [Algebra ℂ B] {p : Triple A} {P : Block A}

theorem Exchange.map (hp : Exchange p P) (φ : A →ₐ[ℂ] B) :
    Exchange (φ ∘ p) (φ.mapMatrix P) := by
  refine ⟨by rw [← map_mul,hp.square,map_one],by rw [← map_trace,hp.trace,map_one],?_,?_⟩
  · intro i
    simpa only [total,Pi.add_apply,Ring.lie_def,map_sub,map_mul,map_add,map_T,map_lift,map_zero]
      using congrArg φ.mapMatrix (hp.invariant i)
  · intro i
    simpa only [Ring.lie_def,map_sub,map_mul,map_T,map_twist]
      using congrArg φ.mapMatrix (hp.cross i)

end Fundamental
end Kpz.Yangian.Corrected
