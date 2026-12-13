module

public import Mbl.Probability.Packet
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor sums and differences of observables

For uncoupled systems, expectations in a product vector add and residuals
satisfy the triangle inequality. This allows a single spectral test on a
tensor difference to compare states from different systems.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Kronecker

namespace Mbl.Probability.Tensor

open Packet

variable {ι κ : Type*}

def vec (x : ι → ℂ) (y : κ → ℂ) : ι × κ → ℂ := fun p => x p.1 * y p.2

lemma vec_add_left (x u : ι → ℂ) (y : κ → ℂ) :
    vec (x + u) y = vec x y + vec u y := by ext; simp [vec, add_mul]

lemma vec_add_right (x : ι → ℂ) (y v : κ → ℂ) :
    vec x (y + v) = vec x y + vec x v := by ext; simp [vec, mul_add]

lemma vec_sub_left (x u : ι → ℂ) (y : κ → ℂ) :
    vec (x - u) y = vec x y - vec u y := by ext; simp [vec, sub_mul]

lemma vec_sub_right (x : ι → ℂ) (y v : κ → ℂ) :
    vec x (y - v) = vec x y - vec x v := by ext; simp [vec, mul_sub]

lemma vec_smul_left (c : ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    vec (c • x) y = c • vec x y := by ext; simp [vec, mul_assoc]

lemma vec_smul_right (c : ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    vec x (c • y) = c • vec x y := by
  funext p
  simp only [vec, Pi.smul_apply, smul_eq_mul]
  ring

variable [Fintype ι] [Fintype κ]

lemma size_vec (x : ι → ℂ) (y : κ → ℂ) : size (vec x y) = size x * size y := by
  have h : size (vec x y) ^ 2 = (size x * size y) ^ 2 := by
    simp only [mul_pow, size_sq, Fintype.sum_prod_type, vec, norm_mul, sum_mul_sum]
  exact le_antisymm (le_of_sq_le_sq h.le (mul_nonneg (size_nonneg _) (size_nonneg _)))
    (le_of_sq_le_sq h.ge (size_nonneg _))

lemma dot (x u : ι → ℂ) (y v : κ → ℂ) :
    star (vec x y) ⬝ᵥ vec u v = (star x ⬝ᵥ u) * (star y ⬝ᵥ v) := by
  simp only [dotProduct, vec, Fintype.sum_prod_type, Pi.star_apply, star_mul, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma action (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ vec x y = vec (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨i,j⟩
  simp only [mulVec, dotProduct, vec, Fintype.sum_prod_type, kronecker_apply, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι] [DecidableEq κ]

def total (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  H ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ G

def diff (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  H ⊗ₖ (1 : Matrix κ κ ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ G

omit [Fintype ι] [Fintype κ] in
lemma total_hermitian {H : Matrix ι ι ℂ} {G : Matrix κ κ ℂ}
    (hH : H.IsHermitian) (hG : G.IsHermitian) : (total H G).IsHermitian := by
  rw [IsHermitian, total, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    hH.eq, hG.eq, conjTranspose_one, conjTranspose_one]

omit [Fintype ι] [Fintype κ] in
lemma diff_hermitian {H : Matrix ι ι ℂ} {G : Matrix κ κ ℂ}
    (hH : H.IsHermitian) (hG : G.IsHermitian) : (diff H G).IsHermitian := by
  rw [IsHermitian, diff, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_kronecker,
    hH.eq, hG.eq, conjTranspose_one, conjTranspose_one]

omit [Fintype ι] [Fintype κ] in
lemma total_line (H A : Matrix ι ι ℂ) (G B : Matrix κ κ ℂ) (c : ℂ) :
    total (H + c • A) (G + c • B) = total H G + c • total A B := by
  simp only [total, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, smul_add]
  abel

omit [Fintype ι] [Fintype κ] in
lemma diff_line (H A : Matrix ι ι ℂ) (G B : Matrix κ κ ℂ) (c : ℂ) :
    diff (H + c • A) (G + c • B) = diff H G + c • diff A B := by
  simp only [diff, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, smul_sub]
  abel

lemma total_mul (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    total H G *ᵥ vec x y = vec (H *ᵥ x) y + vec x (G *ᵥ y) := by
  rw [total, add_mulVec, action, action, one_mulVec, one_mulVec]

lemma diff_mul (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ) (x : ι → ℂ) (y : κ → ℂ) :
    diff H G *ᵥ vec x y = vec (H *ᵥ x) y - vec x (G *ᵥ y) := by
  rw [diff, sub_mulVec, action, action, one_mulVec, one_mulVec]

lemma diff_elem (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ)
    (x u : ι → ℂ) (y v : κ → ℂ) :
    elem (vec x y) (diff H G) (vec u v) =
      elem x H u * (star y ⬝ᵥ v) - (star x ⬝ᵥ u) * elem y G v := by
  rw [elem, diff_mul, dotProduct_sub, dot, dot]
  rfl

lemma diff_diag (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ)
    {x : ι → ℂ} {y : κ → ℂ} (hx : size x = 1) (hy : size y = 1) :
    elem (vec x y) (diff H G) (vec x y) = elem x H x - elem y G y := by
  simp [diff_elem, dot_self, hx, hy]

lemma diff_residual (H : Matrix ι ι ℂ) (G : Matrix κ κ ℂ)
    {x : ι → ℂ} {y : κ → ℂ} (hx : size x = 1) (hy : size y = 1) (e : ℝ) :
    size (diff H G *ᵥ vec x y) ≤ size (H *ᵥ x - (e : ℂ) • x) +
      size (G *ᵥ y - (e : ℂ) • y) := by
  have h : diff H G *ᵥ vec x y =
      vec (H *ᵥ x - (e : ℂ) • x) y - vec x (G *ᵥ y - (e : ℂ) • y) := by
    rw [diff_mul, vec_sub_left, vec_sub_right, vec_smul_left, vec_smul_right]
    abel
  have hs (a b : ι × κ → ℂ) : size (a - b) ≤ size a + size b := by
    rw [size, WithLp.toLp_sub]
    exact norm_sub_le _ _
  rw [h]
  refine (hs _ _).trans_eq ?_
  rw [size_vec, size_vec, hx, hy, one_mul, mul_one]

end Mbl.Probability.Tensor
