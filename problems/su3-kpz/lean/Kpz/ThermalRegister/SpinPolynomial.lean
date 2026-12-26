import Kpz.ThermalRegister.SpinAdjoint

/-!
# The quadratic site spin as an adjoint Casimir

Expanding the double commutator produces the square of the mixed
Casimir with the adjoint representation. Reordering the two register
generators costs a linear term, whose coefficients are fixed matrices
on the physical site.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

lemma adjoint_column (hb : IsAdjoint B) (a b : Fin N) :
    ∑ i, B.T a i b • S.V.T i = adM (S.V.T a) (S.V.T b) := by
  unfold IsAdjoint at hb
  simp only [hb,ad_apply,S.V.comm,Finset.smul_sum,smul_smul]

lemma adjoint_product (hb : IsAdjoint B) (a j b : Fin N) :
    ∑ i, (B.T a * B.T j) i b • S.V.T i =
      adM (S.V.T a) (adM (S.V.T j) (S.V.T b)) := by
  rw [← adjoint_column hb j b,map_sum]
  simp_rw [Matrix.mul_apply,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul,← adjoint_column hb a k,Finset.smul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_smul,mul_comm]

lemma expand_square (hb : IsAdjoint B) (A : Rep S.𝔤 α) (b : Fin N) :
    expand S (pairX A B * pairX A B) b =
      ∑ a, ∑ j, (A.T a*A.T j) ⊗ₖ adM (S.V.T a) (adM (S.V.T j) (S.V.T b)) := by
  rw [pairX,Finset.sum_mul,expand_sum]
  exact sum_congr rfl fun a _ => by
    simp only [Finset.mul_sum,expand_sum,← mul_kronecker_mul,expand_kron,adjoint_product hb]

def orderTerm (S : Setting N d) (b t : Fin N) :=
  ∑ a, ∑ j, (Complex.I * (S.𝔤.f a j t:ℂ)) • (adM (S.V.T j) (S.V.T b) * S.V.T a)

def orderError (A : Rep S.𝔤 α) (b : Fin N) :=
  ∑ t, A.T t ⊗ₖ orderTerm S b t

lemma order_error (A : Rep S.𝔤 α) (b : Fin N) :
    orderError A b =
      ∑ a, ∑ j, adM (A.T a) (A.T j) ⊗ₖ (adM (S.V.T j) (S.V.T b) * S.V.T a) := by
  simp only [orderError,orderTerm,kron_sum,kronecker_smul,ad_apply,A.comm,smul_kronecker,
    sum_kron,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma bracket_kron (X Y : Matrix α α ℂ) (D E : One d) :
    adM (X ⊗ₖ D) (Y ⊗ₖ E) = (X*Y) ⊗ₖ adM D E + adM X Y ⊗ₖ (E*D) := by
  simp only [ad_apply,← mul_kronecker_mul,kron_sub,sub_kron]
  abel

/-- The single commutator is linear in the adjoint interaction, with no correction. -/
lemma physical_linear (hb : IsAdjoint B) (A : Rep S.𝔤 α) (b : Fin N) :
    adM (Xof A) (siteR S.V b) = expand S (pairX A B) b := by
  rw [pairX,expand_sum,Xof,ad_apply,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [expand_kron,adjoint_column hb]
  simp only [siteR,ad_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kron_sub]

lemma physical_polynomial (hb : IsAdjoint B) (A : Rep S.𝔤 α) (b : Fin N) :
    physicalSquare A b = expand S (pairX A B * pairX A B) b + orderError A b := by
  have hs (Z : PairM α (Fin d)) :
      adM (Xof A) Z = ∑ a, adM (A.T a ⊗ₖ S.V.T a) Z := by
    simp only [Xof,ad_apply,Finset.mul_sum,Finset.sum_mul,sum_sub_distrib]
  have ht : adM (Xof A) (siteR S.V b) = ∑ j, A.T j ⊗ₖ adM (S.V.T j) (S.V.T b) := by
    rw [hs]
    refine sum_congr rfl fun j _ => ?_
    simp only [siteR,ad_apply,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,kron_sub]
  rw [physicalSquare,ht,hs,expand_square hb,order_error]
  simp only [map_sum,bracket_kron,sum_add_distrib]

lemma order_comm (A : Rep S.𝔤 α) (b : Fin N) (Y : Matrix α α ℂ) :
    adM (orderError A b) (auxHom α _ Y) =
      ∑ t, adM (A.T t) Y ⊗ₖ orderTerm S b t := by
  simp only [orderError,ad_apply,auxHom_apply,Finset.sum_mul,Finset.mul_sum,sub_kron,
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,sum_sub_distrib]

end Casimir

end Kpz.ThermalRegister
