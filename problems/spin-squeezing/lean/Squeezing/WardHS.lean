module

public import Squeezing.VelocityThermal
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Hilbert–Schmidt estimates for finite spin operators

The unnormalized trace norm of the squared absolute value gives the
Hilbert–Schmidt norm. This normalization lets a factor of the square root
of the density reproduce the thermal norm exactly.
-/

noncomputable section
namespace Squeezing.Ward
open Conjecture ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity
open scoped InnerProductSpace

variable {N : ℕ} {A B C : Op N} {ι : Type*} [Fintype ι]

def hs (A : Op N) := Real.sqrt (basisTrace (star A*A)).re

theorem hs_nonneg : 0 ≤ hs A := Real.sqrt_nonneg _

theorem trace_basis (A : Op N) (b : OrthonormalBasis ι ℂ (Space N)) :
    basisTrace A = ∑ i, inner ℂ (b i) (A (b i)) := by
  rw [trace_eq,LinearMap.trace_eq_sum_inner _ b]
  rfl

theorem hs_basis (b : OrthonormalBasis ι ℂ (Space N)) : hs A^2 = ∑ i, ‖A (b i)‖^2 := by
  have he : (basisTrace (star A*A)).re = ∑ i, ‖A (b i)‖^2 := by
    rw [trace_basis _ b,Complex.re_sum]
    simp only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,norm_square]
  rw [hs,he,Real.sq_sqrt (by positivity)]

theorem hs_sq : hs A ^ 2 = (basisTrace (star A*A)).re := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hs_basis b,trace_basis _ b,Complex.re_sum]
  simp only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,norm_square]

theorem hs_entries (b : OrthonormalBasis ι ℂ (Space N)) :
    hs A ^ 2 = ∑ i, ∑ j, ‖inner ℂ (b j) (A (b i))‖^2 := by
  simp only [b.sum_sq_norm_inner_right,hs_basis b]

def hsColumns (b : OrthonormalBasis ι ℂ (Space N)) (A : Op N) :
    PiLp 2 (fun _ : ι => Space N) := WithLp.toLp 2 (fun i => A (b i))

theorem hs_columns (b : OrthonormalBasis ι ℂ (Space N)) :
    hs A = ‖hsColumns b A‖ := by
  apply (sq_eq_sq₀ hs_nonneg (norm_nonneg _)).mp
  rw [hs_basis b,PiLp.norm_sq_eq_of_L2]
  rfl

theorem hs_add : hs (A+B) ≤ hs A + hs B := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hs_columns b,hs_columns b,hs_columns b]
  exact norm_add_le (hsColumns b A) (hsColumns b B)

theorem hs_sub : hs (A-B) ≤ hs A + hs B := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hs_columns b,hs_columns b,hs_columns b]
  exact norm_sub_le (hsColumns b A) (hsColumns b B)

theorem hs_smul {z : ℂ} : hs (z • A) = ‖z‖ * hs A := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hs_columns b,hs_columns b]
  exact norm_smul z (hsColumns b A)

theorem hs_star : hs (star A) = hs A := by
  rw [hs,hs,star_star,cyclic]

theorem hs_mul_left : hs (A*B) ≤ ‖A‖ * hs B := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  apply (sq_le_sq₀ hs_nonneg (mul_nonneg (norm_nonneg _) hs_nonneg)).mp
  rw [mul_pow,hs_basis b,hs_basis b,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

theorem hs_mul_right : hs (A*B) ≤ ‖B‖ * hs A := by
  rw [←hs_star,star_mul]
  refine hs_mul_left.trans_eq ?_
  rw [hs_star,ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]

theorem hs_comm_mul :
    hs (comm (A*B) C) ≤ ‖A‖ * hs (comm B C) + ‖B‖ * hs (comm A C) := by
  have he : comm (A*B) C = A * comm B C + comm A C * B := by
    change A*B*C-C*(A*B)=A*(B*C-C*B)+(A*C-C*A)*B
    simp only [mul_sub,sub_mul,mul_assoc]
    abel
  rw [he]
  exact hs_add.trans (add_le_add hs_mul_left hs_mul_right)

end Squeezing.Ward
