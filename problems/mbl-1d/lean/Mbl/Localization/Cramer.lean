module

public import Mbl.Localization.Resonance
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# A weighted Cramer bound independent of the ambient dimension

The determinant is bounded by the product of the absolute row sums.
Rows which are rows of the identity contribute one. A diagonal change
of basis can then be used to keep all cofactors bounded while attenuating
the right hand side of a linear system.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I]
    {S : Finset I} {A : Matrix I I ℝ} {C : ℝ}

/-- Bounding the determinant by the permanent and then summing over
all maps instead of just permutations gives an elementary row bound. -/
theorem det_row_bound (A : Matrix I I ℝ) : |A.det| ≤ ∏ i, ∑ j, |A i j| := by
  classical
  let f : Equiv.Perm I → I → I := fun σ i => σ i
  have hf : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
  let g : (I → I) → ℝ := fun x => ∏ i, |A i (x i)|
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.prod_sum]
  calc
    _ ≤ ∑ σ : Equiv.Perm I, |((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, Aᵀ (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm I, g (f σ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, abs_prod, f, g]
    _ = ∑ x ∈ Finset.univ.image f, g x := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ x : I → I, g x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _

/-- Every cofactor obeys the same bound when an active row contributes
at most `C ≥ 1` and every other row contributes at most one. -/
theorem cofactor_row_bound (hc : 1 ≤ C) (h : ∀ i, ∑ j, |A i j| ≤ if i ∈ S then C else 1)
    (i j : I) : |A.adjugate i j| ≤ C ^ S.card := by
  rw [Matrix.adjugate_apply]
  refine (det_row_bound _).trans ?_
  calc
    _ ≤ ∏ k : I, if k ∈ S then C else 1 := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ?_
      intro k _
      by_cases hk : k = j
      · subst k
        by_cases hj : j ∈ S <;> simp [Matrix.updateRow_self, Pi.single_apply, apply_ite abs, hj, hc]
      · rw [Matrix.updateRow_ne hk]
        exact h k
    _ = C ^ S.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Cramer's identity as a bound, valid also at singular matrices. -/
theorem cramer_bound (hc : 1 ≤ C) (h : ∀ i, ∑ j, |A i j| ≤ if i ∈ S then C else 1)
    (v : I → ℝ) (i : I) :
    |A.det| * |v i| ≤ C ^ S.card * ∑ j, |(A *ᵥ v) j| := by
  have he : A.adjugate *ᵥ A *ᵥ v = A.det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← abs_mul, show A.det * v i = _ from (congrFun he i).symm, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs (fun j => A.adjugate i j * (A *ᵥ v) j) _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (cofactor_row_bound hc h i j) (abs_nonneg _)

/-- Rescale the coordinates of a linear system by nonzero weights. -/
def weighted (A : Matrix I I ℝ) (w : I → ℝ) :=
  Matrix.diagonal w * A * Matrix.diagonal (fun i => (w i)⁻¹)

theorem weighted_apply (A : Matrix I I ℝ) (w : I → ℝ) (i j : I) :
    weighted A w i j = w i * A i j / w j := by
  rw [weighted, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]

theorem weighted_det (A : Matrix I I ℝ) {w : I → ℝ} (hw : ∀ i, w i ≠ 0) :
    (weighted A w).det = A.det := by
  rw [weighted, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_inv_distrib, mul_right_comm, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr
      fun i _ => hw i), one_mul]

theorem weighted_mulVec (A : Matrix I I ℝ) {w : I → ℝ} (hw : ∀ i, w i ≠ 0)
    (v : I → ℝ) (i : I) :
    (weighted A w *ᵥ (fun j => w j * v j)) i = w i * (A *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct, weighted_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (hw j), mul_assoc]

end Mbl.Localization
