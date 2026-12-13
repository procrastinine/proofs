module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Basic

/-!
# Determinants of compressions

Varying one singular value changes a compression by a matrix of
rank at most one. The determinant is therefore affine in that
singular value. We can bound it by its values at plus and minus
one, with a cost equal to the singular value if this exceeds one.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {k n : ℕ}

lemma det_contraction {A : Matrix (Fin k) (Fin k) ℂ} (h : ‖A‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  cases isEmpty_or_nonempty (Fin k) with
  | inl hi =>
    have he : A = 1 := Subsingleton.elim _ _
    simp [he]
  | inr hi =>
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Matrix (Fin k) (Fin k) ℂ) 1).exists_bound_of_continuousOn
      (Continuous.matrix_det continuous_id).continuousOn
    by_contra! ht
    obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt C ht
    have h₁ : ‖A^p‖ ≤ 1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) h)
    have h₂ := hC (A^p) (by simpa using h₁)
    exact hp.not_ge (by simpa only [id_eq,Matrix.det_pow,norm_pow] using h₂)

private def pencil (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) (x : ℂ) :
    Matrix (Fin k ⊕ Unit) (Fin k ⊕ Unit) ℂ :=
  Matrix.fromBlocks A (replicateCol Unit (x • u)) (replicateRow Unit (-v)) 1

private lemma pencil_det (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) (x : ℂ) :
    (pencil A u v x).det = (A + x • vecMulVec u v).det := by
  let _ : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
  rw [pencil,det_fromBlocks₂₂,det_one,one_mul,invOf_one,Matrix.mul_one]
  congr 1
  ext i j
  simp [Matrix.mul_apply,sub_eq_add_neg,vecMulVec_apply]

private lemma pencil_column (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) (x : ℂ) :
    pencil A u v x = (pencil A u v 0).updateCol (.inr ())
      (((x+1)/2) • (pencil A u v 1)ᵀ (.inr ()) +
        ((1-x)/2) • (pencil A u v (-1))ᵀ (.inr ())) := by
  ext i j
  cases i <;> cases j <;> simp [pencil] <;> ring

lemma det_rank_one (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ) (x : ℂ) :
    (A + x • vecMulVec u v).det =
      (x+1)/2 * (A + vecMulVec u v).det + (1-x)/2 * (A - vecMulVec u v).det := by
  rw [← pencil_det,pencil_column,det_updateCol_add,det_updateCol_smul,det_updateCol_smul]
  have he (t : ℂ) : (pencil A u v 0).updateCol (.inr ()) ((pencil A u v t)ᵀ (.inr ())) =
      pencil A u v t := by
    ext i j
    cases i <;> cases j <;> simp [pencil]
  rw [he,he,pencil_det,pencil_det,one_smul,neg_smul,one_smul,← sub_eq_add_neg]

lemma det_large (A : Matrix (Fin k) (Fin k) ℂ) (u v : Fin k → ℂ)
    {r M : ℝ} (hr : 1 ≤ r) (hp : ‖(A + vecMulVec u v).det‖ ≤ M)
    (hm : ‖(A - vecMulVec u v).det‖ ≤ M) :
    ‖(A + (r:ℂ) • vecMulVec u v).det‖ ≤ M*r := by
  rw [det_rank_one]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul _ (Matrix.det _),← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_sub, norm_div,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ r+1),
    abs_of_nonpos (by linarith : 1-r ≤ 0),show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  linarith only [mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ r+1),
    mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ r-1)]

lemma compressed_update (A : Matrix (Fin k) (Fin n) ℂ) (B : Matrix (Fin n) (Fin k) ℂ)
    (v : Fin n → ℂ) (j : Fin n) (x : ℂ) :
    A * diagonal (Function.update v j x) * B = A * diagonal (Function.update v j 0) * B +
      x • vecMulVec (fun i => A i j) (B j) := by
  ext i l
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun a => A i a * Function.update v j 0 a * B a l)
        (Finset.mem_univ j)]
  have he (y : ℂ) :
      (∑ a ∈ Finset.univ.erase j, A i a * Function.update v j y a * B a l) =
        ∑ a ∈ Finset.univ.erase j, A i a * v a * B a l :=
    Finset.sum_congr rfl fun a ha => by rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  rw [he,he,Function.update_self,Function.update_self]
  ring

end Kpz.Profile.UniformColour.Certificate.Angular
