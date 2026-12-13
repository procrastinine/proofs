module

public import Quench.Three.Characters.FourAlgebra

/-!
# Existence and generation of the scalar matrix model

The matrix equations of a scalar model imply the modular relations.
The diagonal projections are polynomials in the translation and recover
each matrix unit by taking the corresponding block of the inversion.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

open Matrix Polynomial

variable {K : Type*} [Field K] {R : Phases K}

theorem eval_diagonal (z : Index → K) (p : K[X]) :
    aeval (diagonal z) p = diagonal (fun i => p.eval (z i)) := by
  change aeval (diagonalAlgHom K z) p = _
  rw [aeval_algHom_apply,aeval_pi_apply]
  rfl

theorem Phases.diagonal_projector (R : Phases K) (i : Index) :
    R.projector (diagonal R.z) i = Matrix.single i i 1 := by
  rw [Phases.projector,eval_diagonal]
  ext j k
  by_cases h : i = j
  · subst j
    simp [diagonal_apply,Lagrange.eval_basis_self R.inj.injOn (mem_univ i),Matrix.single]
  simp [diagonal_apply,Lagrange.eval_basis_of_ne h (mem_univ j),h,Matrix.single]

theorem Phases.diagonal_polynomial (R : Phases K) :
    aeval (diagonal R.z) R.polynomial = 0 := by
  rw [eval_diagonal]
  have he (i : Index) : R.polynomial.eval (R.z i) = 0 := by
    rw [Phases.polynomial,eval_prod]
    apply Finset.prod_eq_zero (mem_univ i)
    simp
  simp [he]

namespace Model

variable (M : Model R)

theorem square_matrix : (Matrix.of M.B)^2 = 1 := by
  ext i j
  simp only [sq,Matrix.mul_apply,of_apply,M.square,M.unit,Matrix.one_apply]

theorem forward_matrix : Matrix.of M.B * diagonal R.z * Matrix.of M.B =
    diagonal (fun i => (R.z i)⁻¹) * Matrix.of M.B * diagonal (fun i => (R.z i)⁻¹) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [Matrix.mul_diagonal,of_apply]
  rw [mul_right_comm,← smul_eq_mul,← M.forward]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul]
  ring

theorem cube_matrix : (Matrix.of M.B * diagonal R.z)^3 = 1 := by
  have he : diagonal (fun i => (R.z i)⁻¹) * diagonal R.z = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    simp [R.ne]
  rw [pow_succ,sq,← mul_assoc,← mul_assoc,M.forward_matrix,
    mul_assoc _ (diagonal (fun i => (R.z i)⁻¹)),he,mul_one]
  rw [mul_assoc _ (Matrix.of M.B) (Matrix.of M.B),← sq,M.square_matrix,mul_one,he]

theorem relations : Relations R (Matrix.of M.B) (Matrix.diagonal R.z) :=
  ⟨M.square_matrix,M.cube_matrix,R.diagonal_polynomial⟩

theorem generation :
    Algebra.adjoin K ({Matrix.of M.B,diagonal R.z} : Set (Matrix Index Index K)) = ⊤ := by
  let D := Algebra.adjoin K ({Matrix.of M.B,diagonal R.z} : Set (Matrix Index Index K))
  have hs : Matrix.of M.B ∈ D := Algebra.subset_adjoin (by simp)
  have ht : diagonal R.z ∈ D := Algebra.subset_adjoin (by simp)
  have hp (p : K[X]) : aeval (diagonal R.z) p ∈ D := by
    induction p using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add]; exact D.add_mem ha hb
    | monomial n r =>
      rw [aeval_monomial]
      exact D.mul_mem (D.algebraMap_mem r) (D.pow_mem ht n)
  have hd (i : Index) : Matrix.single i i (1:K) ∈ D :=
    R.diagonal_projector i ▸ hp (Lagrange.basis univ R.z i)
  have hm (i j : Index) (x : K) : Matrix.single i j x ∈ D := by
    have he := D.smul_mem (D.mul_mem (D.mul_mem (hd i) hs) (hd j)) (x / M.B i j)
    rw [single_mul_mul_single,of_apply,one_mul,mul_one,Matrix.smul_single,smul_eq_mul,
      div_mul_cancel₀ _ (M.nonzero i j)] at he
    exact he
  refine top_unique fun X _ => ?_
  rw [Matrix.matrix_eq_sum_single X]
  exact D.sum_mem fun i _ => D.sum_mem fun j _ => hm i j _

end Model

end Quench.Potts.FourPhase
end
