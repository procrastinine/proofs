module

public import Quench.Potts.Analytic.UnitaryProduct

/-!
# Closing the auxiliary index

Each term in the trace is a compression. Projecting the colour vectors
before taking that compression recovers the dimension of the mean-zero
space in the estimate.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Matrix
open scoped Matrix.Norms.L2Operator

variable {C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {u r : ℂ} {n : ℕ}

def includeColour (D : Type*) [DecidableEq D] (j : C) : Matrix (D × C) D ℂ :=
  Matrix.of fun p b => if p.1 = b then meanZero j p.2 else 0

theorem includeColour_gram (j : C) :
    (includeColour D j)ᴴ * includeColour D j =
      (1 - (Fintype.card C : ℂ)⁻¹) • (1 : Matrix D D ℂ) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  by_cases hbc : b = c
  · subst c
    simp [includeColour, apply_ite star, ite_mul, mul_ite, sum_meanZero_mul]
    simp [meanZero]
  · simp [includeColour, apply_ite star, ite_mul, mul_ite, hbc, Ne.symm hbc]

theorem includeColour_norm [Nonempty D] (j : C) :
    ‖includeColour D j‖ * ‖includeColour D j‖ = 1 - (Fintype.card C : ℝ)⁻¹ := by
  rw [← l2_opNorm_conjTranspose_mul_self, includeColour_gram, norm_smul, norm_one, mul_one]
  have : Nonempty C := ⟨j⟩
  have h : 1 ≤ (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show 1 - (Fintype.card C : ℂ)⁻¹ = ((1 - (Fintype.card C : ℝ)⁻¹ : ℝ) : ℂ) by simp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))]

theorem joined_include (hn : 0 < n) (j k : C) (a b : Word C n) :
    (joined C n u r * includeColour (Word C n) j) (a,k) b = chain u r a b k j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp only [includeColour, joined, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simpa only [Matrix.mul_apply, P, of_apply, meanZero_symm j] using
    congrArg (fun M : Matrix C C ℂ => M k j) (chain_P (u := u) (r := r) hn a b)

theorem compress (hn : 0 < n) (j : C) (a b : Word C n) :
    ((includeColour (Word C n) j)ᴴ * (joined C n u r * includeColour (Word C n) j)) a b =
      chain u r a b j j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  have he (p : Word C n × C) :
      (includeColour (Word C n) j)ᴴ a p = if p.1 = a then (meanZero j p.2 : ℂ) else 0 := by
    simp [includeColour, apply_ite star]
  simp only [he, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, joined_include hn]
  simpa only [Matrix.mul_apply, P, of_apply] using
    congrArg (fun M : Matrix C C ℂ => M j j) (P_chain (u := u) (r := r) hn a b)

theorem Boundary.partial_trace [Nonempty C] (h : Boundary C u r) (hn : 0 < n) :
    ‖(Matrix.of fun a b : Word C n => (chain u r a b).trace)‖ ≤
      (Fintype.card C : ℝ) - 1 := by
  let E := includeColour (Word C n) (C := C)
  have he : (Matrix.of fun a b : Word C n => (chain u r a b).trace) =
      ∑ j, (E j)ᴴ * (joined C n u r * E j) := by
    ext a b
    simp only [of_apply, trace, diag_apply, Matrix.sum_apply, E, compress hn]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : C, (1 - (Fintype.card C : ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      refine (l2_opNorm_mul _ _).trans ?_
      rw [l2_opNorm_conjTranspose, ← includeColour_norm (D := Word C n) j]
      refine mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans ?_) (norm_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (h.norm_product hn)
    _ = _ := by
      simp

end Quench.Potts.Inversion
end
