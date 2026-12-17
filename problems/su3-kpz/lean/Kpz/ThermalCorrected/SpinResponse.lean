import Kpz.ThermalCorrected.SpinThird
import Kpz.YangianCorrected.ConjugationJet

/-!
# The first nonzero coefficients of the spin response

The linear term vanishes under either partial trace. The quadratic
loss is the physical variance, and the physical vector in the cubic
response is exactly the corrected charge in the second logarithm.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian.Corrected Complex Matrix Kpz.LaxFamily Kpz.ThermalCurrent
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {T : Cartesian (Matrix α α ℂ)} {Q Z : Cartesian (Matrix ι ι ℂ)}
variable {P : Matrix ι ι ℂ}

open Conjugation PowerSeries

variable {M F : PowerSeries (Matrix (α × ι) (α × ι) ℂ)} {a b : ℂ}

lemma axis_trace (T : Cartesian (Matrix α α ℂ)) (M : Matrix (α × ι) (α × ι) ℂ) :
    trL ⁅M,axis T ι⁆ = 0 := by
  rw [Ring.lie_def,trL_sub,axis,trL_kron_one_comm,sub_self]

lemma vector_contract (h : Invariant (state P) Q) (hz : Cartesian.Vector Q Z)
    (T : Cartesian (Matrix α α ℂ)) :
    contract P ⁅spinBond T Z,axis T ι⁆ = 0 := by
  have h₀ := (h.static 1).one hz.yz
  have h₁ := (h.static 2).one hz.zx
  have h₂ := (h.static 0).one hz.xy
  have he (i : Fin 3) : ⁅T i ⊗ₖ Z i,axis T ι⁆ = ⁅T i,T 2⁆ ⊗ₖ Z i := by
    rw [axis,Ring.lie_def,Ring.lie_def,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,sub_kron]
  simp only [spinBond,Fin.sum_univ_three,add_lie,he,map_add,contract_tensor,
    h₀,h₁,h₂,zero_smul,add_zero]

lemma nat_scalar {A : Type*} [Ring A] [Algebra ℂ A] (n : ℕ) (X : A) :
    (n:A) * X = (n:ℂ) • X := by rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul]

lemma trace_linear (hm : Carries M F (axis T ι)) :
    trL (coeff 1 F) = 0 := by
  rw [hm.one,← neg_one_smul ℂ,trL_smul,axis_trace,smul_zero]

lemma physical_linear (hm : Carries M F (axis T ι))
    (h : Invariant (state P) Q) (h₁ : coeff 1 M = a • spinBond T Q) :
    contract P (coeff 1 F) = 0 := by
  rw [hm.one,h₁,smul_commutator,map_neg,map_smul,vector_contract h h.spin,smul_zero,neg_zero]

theorem physical_quadratic (hm : Carries M F (axis T ι))
    (ht : Cartesian.Vector T T) (h : Invariant (state P) Q) (hz : Cartesian.Vector Q Z)
    (h₁ : coeff 1 M = a • spinBond T Q) (h₂ : secondLog M = b • spinBond T Z) :
    contract P (coeff 2 F) = (a^2 * variance (state P) Q) • T 2 := by
  have he := congrArg (contract P) hm.two
  have h₀ (X : Matrix (α × ι) (α × ι) ℂ) : (2:Matrix (α × ι) (α × ι) ℂ) * X =
      (2:ℂ) • X := by simpa using nat_scalar 2 X
  rw [h₀,map_smul,h₁,h₂,smul_commutator,smul_commutator,comm_smul,smul_commutator,
    map_sub,map_smul,map_smul,map_smul,physical_second ht h,vector_contract h hz,
    smul_zero,sub_zero,smul_smul,smul_smul] at he
  apply (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0))
  dsimp only
  rw [he,smul_smul]
  congr 1
  ring

theorem trace_quadratic (hm : Carries M F (axis T ι))
    (ht : Invariant (ntrL α) T) (h : Cartesian.Vector Q Q)
    (h₁ : coeff 1 M = a • spinBond T Q) :
    trL (coeff 2 F) = (-(a^2) * variance (ntrL α) T) • Q 2 := by
  have he := congrArg trL hm.two
  have h₀ (X : Matrix (α × ι) (α × ι) ℂ) : (2:Matrix (α × ι) (α × ι) ℂ) * X =
      (2:ℂ) • X := by simpa using nat_scalar 2 X
  rw [h₀,trL_smul,h₁,smul_commutator,smul_commutator,comm_smul,trL_sub,trL_smul,trL_smul,
    left_mixed ht h,axis_trace,sub_zero,← neg_smul,smul_smul,smul_smul] at he
  apply (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0))
  dsimp only
  rw [he,smul_smul]
  congr 1
  ring

theorem trace_cubic (hm : Carries M F (axis T ι))
    (ht : Invariant (ntrL α) T) (h : Cartesian.Vector Q Q) (hz : Cartesian.Vector Q Z)
    (h₁ : coeff 1 M = a • spinBond T Q) (h₂ : secondLog M = b • spinBond T Z) :
    trL (coeff 3 F) = (-(a*b) * variance (ntrL α) T) • Z 2 := by
  have he := congrArg trL hm.three
  have h₀ (X : Matrix (α × ι) (α × ι) ℂ) : (2:Matrix (α × ι) (α × ι) ℂ) * X =
      (2:ℂ) • X := by simpa using nat_scalar 2 X
  have h₃ (X : Matrix (α × ι) (α × ι) ℂ) : (3:Matrix (α × ι) (α × ι) ℂ) * X =
      (3:ℂ) • X := by simpa using nat_scalar 3 X
  have h₄ (X : Matrix (α × ι) (α × ι) ℂ) : (12:Matrix (α × ι) (α × ι) ℂ) * X =
      (12:ℂ) • X := by simpa using nat_scalar 12 X
  simp only [h₀,h₃,h₄,h₁,h₂,smul_commutator,comm_smul,trL_sub,trL_add,trL_smul,
    left_mixed ht hz,right_mixed ht hz,axis_trace,third_zero ht h,smul_zero,sub_zero,
    ← neg_smul,smul_smul,← add_smul] at he
  apply (smul_right_injective _ (by norm_num : (12:ℂ) ≠ 0))
  dsimp only
  rw [he,smul_smul]
  congr 1
  ring

end Kpz.ThermalTransport.FiniteRow.SpinMoment
