module

public import Quench.Matrices.Perron

/-!
# A weighted estimate for nonnegative matrices

A common positive left and right eigenvector gives the sharp quadratic-form
bound and the contraction bound in the unweighted Euclidean norm.
-/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Quench.Perron

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {x : ι → ℝ} {a : ℝ}

theorem same_value [Nonempty ι] (hx : ∀ i, 0 < x i) {b : ℝ}
    (he : A *ᵥ x = a • x) (he' : Aᵀ *ᵥ x = b • x) : a = b := by
  have hp : 0 < x ⬝ᵥ x :=
    sum_pos (fun i _ => mul_pos (hx i) (hx i)) univ_nonempty
  apply mul_right_cancel₀ hp.ne'
  have h := dotProduct_mulVec x A x
  rw [← mulVec_transpose, he, he', dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at h
  exact h

private theorem form_sum (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, u i * A i j * v j := by
  simp only [dotProduct, mulVec, mul_sum, mul_assoc]

theorem form_bound (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 < x i)
    (he : A *ᵥ x = a • x) (he' : Aᵀ *ᵥ x = a • x) (y : ι → ℝ) :
    y ⬝ᵥ (A *ᵥ y) ≤ a * (y ⬝ᵥ y) := by
  let w := fun i => y i ^ 2 / x i
  have hw : w ⬝ᵥ x = y ⬝ᵥ y := sum_congr rfl fun i _ =>
    (div_mul_cancel₀ _ (hx i).ne').trans (pow_two _)
  have h₁ : w ⬝ᵥ (A *ᵥ x) = a * (y ⬝ᵥ y) := by
    rw [he, dotProduct_smul, hw, smul_eq_mul]
  have h₂ : x ⬝ᵥ (A *ᵥ w) = a * (y ⬝ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, he', smul_dotProduct, dotProduct_comm x w,
      hw, smul_eq_mul]
  suffices h : 2 * (y ⬝ᵥ (A *ᵥ y)) ≤ w ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ w) by linarith
  simp only [form_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hi := hx i
  have hj := hx j
  dsimp only [w]
  field_simp
  nlinarith only [mul_nonneg (hA i j) (sq_nonneg (y i * x j - x i * y j))]

theorem contraction (hA : ∀ i j, 0 ≤ A i j) (hx : ∀ i, 0 < x i)
    (he : A *ᵥ x = a • x) (he' : Aᵀ *ᵥ x = a • x) (y : ι → ℝ) :
    (A *ᵥ y) ⬝ᵥ (A *ᵥ y) ≤ a ^ 2 * (y ⬝ᵥ y) := by
  have hAA (i j : ι) : 0 ≤ (Aᵀ * A) i j :=
    sum_nonneg fun k _ => mul_nonneg (hA k i) (hA k j)
  have hr : (Aᵀ * A) *ᵥ x = a^2 • x := by
    rw [← mulVec_mulVec, he, mulVec_smul, he', smul_smul, sq]
  have hl : (Aᵀ * A)ᵀ *ᵥ x = a^2 • x := by rw [transpose_mul, transpose_transpose, hr]
  have h := form_bound hAA hx hr hl y
  rwa [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h

end Quench.Perron
end
