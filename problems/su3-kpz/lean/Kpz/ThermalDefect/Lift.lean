import Kpz.ThermalDefect.Pencil
import Kpz.ThermalDefect.Extension

/-!
# Lifting intertwiners at one end to a full interval

A map between registers acts on no physical site. Its local intertwining
condition therefore extends to the entire perturbed Hamiltonian, with
no conditions on the bulk bonds.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

omit [NeZero d] in
lemma intertwine_site {J : Matrix ι κ ℂ}
    (h : X * (J ⊗ₖ (1 : One d)) = (J ⊗ₖ (1 : One d)) * Y)
    (i : Fin n) :
    thA i X * (J ⊗ₖ (1 : Obs d n)) = (J ⊗ₖ (1 : Obs d n)) * thA i Y := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have he := congrFun (congrFun h (a,x i)) (b,y i)
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply,Matrix.one_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at he ⊢
  by_cases e : y = Function.update x i (y i)
  · simpa only [thA_apply,thF,ite_eq_left e] using he
  simp only [thA_apply,thF,ite_eq_right e,mul_zero,zero_mul,Finset.sum_const_zero]

lemma intertwine_end {J : Matrix ι κ ℂ}
    (h : X * (J ⊗ₖ (1 : One d)) = (J ⊗ₖ (1 : One d)) * Y)
    (η : Bond d) (n : ℕ) :
    inserted η X n * (J ⊗ₖ (1 : Obs d (n+1))) =
      (J ⊗ₖ (1 : Obs d (n+1))) * inserted η Y n := by
  rw [inserted,inserted,Matrix.add_mul,Matrix.mul_add,intertwine_site h,free,free,
    siteHom_apply,siteHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one]

/-- A change of basis on the register alone. -/
structure BasisChange (X : Term ι d) (Y : Term κ d) where
  i : Matrix ι κ ℂ
  j : Matrix κ ι ℂ
  left : i*j = 1
  right : j*i = 1
  action : X * (i ⊗ₖ (1 : One d)) = (i ⊗ₖ (1 : One d)) * Y

def BasisChange.lift (h : BasisChange X Y) (η : Bond d) (n : ℕ) :
    Conjugacy (inserted η X n) (inserted η Y n) where
  i := h.i ⊗ₖ (1 : Obs d (n+1))
  j := h.j ⊗ₖ (1 : Obs d (n+1))
  left := by rw [← mul_kronecker_mul,h.left,Matrix.one_mul,one_kronecker_one]
  right := by rw [← mul_kronecker_mul,h.right,Matrix.one_mul,one_kronecker_one]
  action := intertwine_end h.action η n

structure Exact (X : Term ι d) (Y : Term κ d) (Z : Term μ d) where
  i : Matrix ι κ ℂ
  r : Matrix κ ι ℂ
  p : Matrix μ ι ℂ
  j : Matrix ι μ ℂ
  retract : r*i = 1
  section_eq : p*j = 1
  complete : i*r+j*p = 1
  subspace : X * (i ⊗ₖ (1 : One d)) = (i ⊗ₖ (1 : One d)) * Y
  quotient : Z * (p ⊗ₖ (1 : One d)) = (p ⊗ₖ (1 : One d)) * X

def Exact.lift (h : Exact X Y Z) (η : Bond d) (n : ℕ) :
    Extension (inserted η X n) (inserted η Y n) (inserted η Z n) where
  i := h.i ⊗ₖ (1 : Obs d (n+1))
  r := h.r ⊗ₖ (1 : Obs d (n+1))
  p := h.p ⊗ₖ (1 : Obs d (n+1))
  j := h.j ⊗ₖ (1 : Obs d (n+1))
  retract := by rw [← mul_kronecker_mul,h.retract,Matrix.one_mul,one_kronecker_one]
  section_eq := by rw [← mul_kronecker_mul,h.section_eq,Matrix.one_mul,one_kronecker_one]
  complete := by
    rw [← mul_kronecker_mul,← mul_kronecker_mul,← add_kronecker,h.complete,Matrix.one_mul,
      one_kronecker_one]
  subspace := intertwine_end h.subspace η n
  quotient := (intertwine_end h.quotient η n).symm

end Kpz.ThermalDefect
