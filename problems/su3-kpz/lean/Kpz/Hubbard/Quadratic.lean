import Kpz.YangianCorrected.QuadraticTest
import Kpz.YangianCorrected.Samples
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis

/-!
# Operators that are quadratic in fermions

The commutator of two sums of products of one creation and one annihilation operator is again such a sum. Its coefficients form the commutator of the two coefficient matrices. For
coefficients that are the product of a matrix on the positions and a matrix on the spin, the cubic part of the relation for a corrected spin charge therefore vanishes.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Yangian.Corrected
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℂ A]

/-- Annihilation and creation operators with the canonical anticommutation relations. -/
structure Modes (I A : Type*) [DecidableEq I] [Ring A] where
  a : I → A
  b : I → A
  lower : ∀ i j, a i*a j = -(a j*a i)
  raise : ∀ i j, b i*b j = -(b j*b i)
  mixed : ∀ i j, a i*b j = (if i = j then 1 else 0)-b j*a i

namespace Modes
variable (m : Modes I A)

/-- The operator with given coefficients. -/
def quad (M : Matrix I I ℂ) : A := ∑ i, ∑ j, M i j•(m.b i*m.a j)

omit [Fintype I] [Algebra ℂ A] in
theorem pair_commutator (i j k l : I) : ⁅m.b i*m.a j,m.b k*m.a l⁆ = (if j = k then m.b i*m.a l else 0)-(if l = i then m.b k*m.a j else 0) := by
  have h₁ : m.b i*m.a j*(m.b k*m.a l) = (if j = k then m.b i*m.a l else 0)-m.b i*m.b k*(m.a j*m.a l) := by
    calc _ = m.b i*(m.a j*m.b k)*m.a l := by noncomm_ring
      _ = _ := by rw [m.mixed]; split <;> noncomm_ring
  have h₂ : m.b k*m.a l*(m.b i*m.a j) = (if l = i then m.b k*m.a j else 0)-m.b k*m.b i*(m.a l*m.a j) := by
    calc _ = m.b k*(m.a l*m.b i)*m.a j := by noncomm_ring
      _ = _ := by rw [m.mixed]; split <;> noncomm_ring
  have h₃ : m.b k*m.b i*(m.a l*m.a j) = m.b i*m.b k*(m.a j*m.a l) := by rw [m.raise k i,m.lower l j]; noncomm_ring
  rw [Ring.lie_def,h₁,h₂,h₃]
  abel

theorem quad_add (M N : Matrix I I ℂ) : m.quad (M+N) = m.quad M+m.quad N := by
  simp only [quad,Matrix.add_apply,add_smul,sum_add_distrib]

theorem quad_smul (c : ℂ) (M : Matrix I I ℂ) : m.quad (c•M) = c•m.quad M := by
  simp only [quad,Matrix.smul_apply,smul_assoc,smul_sum]

theorem quad_zero : m.quad 0 = 0 := by simp [quad]

theorem quad_sub (M N : Matrix I I ℂ) : m.quad (M-N) = m.quad M-m.quad N := by
  simp only [quad,Matrix.sub_apply,sub_smul,sum_sub_distrib]

theorem quad_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix I I ℂ) : m.quad (∑ i ∈ s, M i) = ∑ i ∈ s, m.quad (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,quad_add,ih]

theorem quad_single (i j : I) (c : ℂ) : m.quad (Matrix.single i j c) = c•(m.b i*m.a j) := by
  rw [quad,sum_eq_single i (fun k _ hk => sum_eq_zero fun l _ => by rw [Matrix.single_apply_of_row_ne hk.symm,zero_smul]) (fun h => (h (mem_univ i)).elim),
    sum_eq_single j (fun l _ hl => by rw [Matrix.single_apply_of_col_ne _ _ hl.symm,zero_smul]) (fun h => (h (mem_univ j)).elim),Matrix.single_apply_same]

/-- The commutator of two quadratic operators. -/
theorem quad_commutator (M N : Matrix I I ℂ) : ⁅m.quad M,m.quad N⁆ = m.quad (M*N-N*M) := by
  have h₁ : ⁅m.quad M,m.quad N⁆ = ∑ i, ∑ j, ∑ k, ∑ l, M i j•N k l•⁅m.b i*m.a j,m.b k*m.a l⁆ := by
    rw [quad,sum_lie]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_lie]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_commutator,quad,lie_sum,smul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [lie_sum,smul_sum]
    exact sum_congr rfl fun l _ => by rw [comm_smul]
  have h₂ : m.quad (M*N) = ∑ i, ∑ j, ∑ k, ∑ l, M i j•N k l•(if j = k then m.b i*m.a l else 0) := by
    simp only [quad,Matrix.mul_apply,sum_smul,smul_ite,smul_zero,mul_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun l _ => by rw [sum_ite_eq,ite_eq_left (mem_univ j)]
  have h₃ : m.quad (N*M) = ∑ i, ∑ j, ∑ k, ∑ l, M i j•N k l•(if l = i then m.b k*m.a j else 0) := by
    have h : ∀ i j k, ∑ l, M i j•N k l•(if l = i then m.b k*m.a j else 0) = (N k i*M i j)•(m.b k*m.a j) := fun i j k => by
      simp only [smul_ite,smul_zero]
      rw [sum_ite_eq',ite_eq_left (mem_univ i),smul_smul,mul_comm]
    simp only [h,quad,Matrix.mul_apply,sum_smul]
    rw [sum_comm]
    rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
  rw [h₁,quad_sub,h₂,h₃]
  simp only [← sum_sub_distrib,← smul_sub,m.pair_commutator]

section Spin
variable {P σ : Type*} [Fintype P] [DecidableEq P] [Fintype σ] [DecidableEq σ] (m : Modes (P × σ) A)

/-- For coefficients that are the product of a matrix on the positions and a matrix on the spin, the relation without the ordered spins has no cubic part. -/
theorem quad_cubic (D : Matrix P P ℂ) {e f h : Matrix σ σ ℂ} (hh : e*f-f*e = h) : ⁅⁅m.quad (D ⊗ₖ e),m.quad (D ⊗ₖ f)⁆,m.quad (D ⊗ₖ h)⁆ = 0 := by
  have h₁ : (D ⊗ₖ e)*(D ⊗ₖ f)-(D ⊗ₖ f)*(D ⊗ₖ e) = (D*D) ⊗ₖ h := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,← hh]
    ext x y
    simp only [Matrix.sub_apply,kroneckerMap_apply]
    ring
  rw [quad_commutator,h₁,quad_commutator,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_assoc,sub_self,quad_zero]

end Spin
end Modes
end Kpz.Hubbard
