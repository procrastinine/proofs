module

public import Quench.Potts.RowLine

/-!
# A uniform estimate on every homogeneous eigenvalue

Taking a largest entry of the eigenvector eliminates dependence on the
chosen coordinate. The row-sum bound is exponential in the circumference,
with explicit dependence on the two complex bond weights.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.RowLine

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J} (L : RowLine C s)

theorem eigenvalue_envelope {M : Matrix (J → C) (J → C) ℂ} {z : ℂ} {B : ℝ}
    (h : M *ᵥ L.v = z • L.v) (hB : 0 ≤ B) (hm : ∀ i j, ‖M i j‖ ≤ B) :
    ‖z‖ ≤ (Fintype.card C : ℝ) ^ Fintype.card J * B := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖L.v i‖)
    ⟨L.pivot, mem_univ _⟩
  have hp := (norm_pos_iff.mpr L.pivot_ne).trans_le (hi _ (mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  have he := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at he
  rw [← norm_mul, ← he]
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum
    (g := fun _ => B * ‖L.v i‖) (fun j hj => ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul (hm i j) (hi _ hj) (norm_nonneg _) hB
  simp [mul_assoc]

theorem homogeneous_envelope (a d : ℂ) :
    ‖L.value (homogeneous C s a d)‖ ≤
      ((Fintype.card C : ℝ) * ((‖a‖ + ‖d‖) *
        (‖a‖ + (Fintype.card C : ℝ) * ‖d‖))) ^ Fintype.card J := by
  rw [mul_pow]
  refine L.eigenvalue_envelope (L.homogeneous_eigen a d) (by positivity) ?_
  intro i j
  rw [homogeneous, Matrix.of_apply, norm_prod, ← card_univ (α := J), ← prod_const]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
  rw [norm_mul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact (norm_add_le _ _).trans (add_le_add
      (by split <;> simp) le_rfl)
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  split <;> simp
  positivity

end Quench.Potts.RowLine
end
