import Kpz.CurrentBound.Concrete

/-!
# Hilbert–Schmidt norms of rectangular matrices and the comparison of two compressions

* `hr`, `vn` — Hilbert–Schmidt norm of rectangular matrices and the Euclidean norm of vectors;
  `norm_trace_le` (Cauchy–Schwarz), `hr_mul_le` (an operator bound on vectors bounds the
  Hilbert–Schmidt norm of products).
* `Kz v` — the map `ψ ↦ v ⊗ ψ`.
* `trace_ptrA` — `Tr(τ_A M) = |A|⁻¹ Tr M`.
* `trace_diff_bound` — the algebraic core of lem:coherent-channel:
  `|Tr(F^*(V^*XV - W^*XW))| ≤ k ‖F‖ (‖XV‖ + ‖X^*W‖)` when `‖(V - W)ψ‖ ≤ k‖ψ‖`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker InnerProductSpace

namespace Kpz.Lax

open Kpz.CurrentBound

-- Prefer ordinary matrix multiplication when elaborating rectangular products with implicit sizes.
attribute [default_instance 110] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Norms of rectangular matrices and vectors -/

section Norms

variable {p q q' : Type*} [Fintype p] [Fintype q] [Fintype q'] [DecidableEq p] [DecidableEq q]
  [DecidableEq q']

/-- `Matrix p q ℂ ≅ ℓ²(p × q)`. -/
def rsEquiv : Matrix p q ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (p × q) where
  toFun M := (WithLp.equiv 2 (p × q → ℂ)).symm (fun x => M x.1 x.2)
  invFun v := Matrix.of (fun i j => (WithLp.equiv 2 _ v) (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The Hilbert–Schmidt norm of a rectangular matrix. -/
def hr (M : Matrix p q ℂ) : ℝ := ‖rsEquiv M‖

lemma inner_rsEquiv (M N : Matrix p q ℂ) : ⟪rsEquiv M, rsEquiv N⟫_ℂ = trace (Mᴴ * N) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply', trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma hr_nonneg (M : Matrix p q ℂ) : 0 ≤ hr M := norm_nonneg _

lemma hr_sq (M : Matrix p q ℂ) : hr M ^ 2 = (trace (Mᴴ * M)).re := by
  unfold hr
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_rsEquiv]
  rfl

lemma norm_trace_le (M N : Matrix p q ℂ) : ‖trace (Mᴴ * N)‖ ≤ hr M * hr N := by
  rw [← inner_rsEquiv]; exact norm_inner_le_norm _ _

lemma hr_sq_sum (M : Matrix p q ℂ) : hr M ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold hr
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type]
  rfl

lemma hr_eq_hn (M : Matrix p p ℂ) : hr M = hn M := rfl

lemma hr_conjTranspose (M : Matrix p q ℂ) : hr Mᴴ = hr M := by
  have h : hr Mᴴ ^ 2 = hr M ^ 2 := by
    rw [hr_sq_sum, hr_sq_sum, Finset.sum_comm]
    simp [conjTranspose_apply]
  exact (pow_left_inj₀ (hr_nonneg _) (hr_nonneg _) two_ne_zero).mp h

/-- The Euclidean norm of a vector. -/
def vn (ψ : q → ℂ) : ℝ := ‖(WithLp.equiv 2 (q → ℂ)).symm ψ‖

lemma vn_nonneg (ψ : q → ℂ) : 0 ≤ vn ψ := norm_nonneg _

lemma vn_sq (ψ : q → ℂ) : vn ψ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  rfl

lemma vn_add_le (ψ φ : q → ℂ) : vn (ψ + φ) ≤ vn ψ + vn φ := by
  unfold vn
  exact norm_add_le (WithLp.toLp 2 ψ) (WithLp.toLp 2 φ)

lemma vn_sq_dot (ψ : q → ℂ) : vn ψ ^ 2 = (star ψ ⬝ᵥ ψ).re := by
  rw [vn_sq, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

lemma hr_sq_cols (M : Matrix p q ℂ) : hr M ^ 2 = ∑ j, vn (fun i => M i j) ^ 2 := by
  rw [hr_sq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [vn_sq]

lemma dot_mulVec_conj (A : Matrix p q ℂ) (x : p → ℂ) (y : q → ℂ) :
    star (A *ᵥ y) ⬝ᵥ x = star y ⬝ᵥ (Aᴴ *ᵥ x) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

lemma vn_mulVec_sq (A : Matrix p q ℂ) (ψ : q → ℂ) :
    vn (A *ᵥ ψ) ^ 2 = (star ψ ⬝ᵥ ((Aᴴ * A) *ᵥ ψ)).re := by
  rw [vn_sq_dot, dot_mulVec_conj, mulVec_mulVec]

lemma vn_mulVec_isometry {A : Matrix p q ℂ} (hA : Aᴴ * A = 1) (ψ : q → ℂ) :
    vn (A *ᵥ ψ) = vn ψ := by
  have h : vn (A *ᵥ ψ) ^ 2 = vn ψ ^ 2 := by
    rw [vn_mulVec_sq, hA, one_mulVec, vn_sq_dot]
  exact (pow_left_inj₀ (vn_nonneg _) (vn_nonneg _) two_ne_zero).mp h

lemma hr_mul_le {D : Matrix p q ℂ} {k : ℝ} (hk : 0 ≤ k) (hD : ∀ ψ, vn (D *ᵥ ψ) ≤ k * vn ψ)
    (X : Matrix q q' ℂ) : hr (D * X) ≤ k * hr X := by
  have h : hr (D * X) ^ 2 ≤ (k * hr X) ^ 2 := by
    rw [hr_sq_cols, mul_pow, hr_sq_cols, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    have e : (fun i => (D * X) i j) = D *ᵥ (fun i => X i j) := by
      funext i; simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (vn_nonneg _) (hD _) 2
  exact (pow_le_pow_iff_left₀ (hr_nonneg _) (by have := hr_nonneg X; positivity)
    two_ne_zero).mp h

lemma dot_sum {ι : Type*} (t : Finset ι) (v : q → ℂ) (f : ι → q → ℂ) :
    v ⬝ᵥ (∑ i ∈ t, f i) = ∑ i ∈ t, v ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma hr_mul_isometry {A : Matrix p q ℂ} (hA : Aᴴ * A = 1) (X : Matrix q q' ℂ) :
    hr (A * X) = hr X := by
  have h : hr (A * X) ^ 2 = hr X ^ 2 := by
    rw [hr_sq, hr_sq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA,
      Matrix.one_mul]
  exact (pow_left_inj₀ (hr_nonneg _) (hr_nonneg _) two_ne_zero).mp h

end Norms

/-! ### `ψ ↦ v ⊗ ψ` -/

section Kz

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `K_v ψ = v ⊗ ψ`. -/
def Kz (v : α → ℂ) : Matrix (α × β) β ℂ := fun x c => if x.2 = c then v x.1 else 0

lemma Kz_mulVec (v : α → ℂ) (ψ : β → ℂ) (x : α × β) : (Kz v *ᵥ ψ) x = v x.1 * ψ x.2 := by
  simp [Kz, mulVec, dotProduct, ite_mul, Finset.sum_ite_eq]

lemma Kz_conj_mul (w v : α → ℂ) :
    (Kz (β := β) w)ᴴ * Kz v = (star w ⬝ᵥ v) • (1 : Matrix β β ℂ) := by
  ext c c'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, Kz, Matrix.smul_apply, Matrix.one_apply, dotProduct,
    Pi.star_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases h : c = c'
  · subst h; simp
  · simp [h, apply_ite star, ite_mul, mul_ite]
    intro hc; exact absurd hc.symm h

lemma siteHom_mul_Kz (N : Matrix β β ℂ) (v : α → ℂ) :
    siteHom α β N * Kz v = Kz v * N := by
  ext ⟨a, c⟩ c'
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [siteHom_apply, kroneckerMap_apply, Matrix.one_apply, Kz, Fintype.sum_prod_type]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

lemma auxHom_mul_Kz (M : Matrix α α ℂ) (v : α → ℂ) :
    auxHom α β M * Kz v = Kz (M *ᵥ v) := by
  ext ⟨a, c⟩ c'
  rw [Matrix.mul_apply]
  simp only [auxHom_apply, kroneckerMap_apply, Matrix.one_apply, Kz, Fintype.sum_prod_type,
    mulVec, dotProduct]
  by_cases h : c = c'
  · subst h; simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [h, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma Kz_aux_site (v : α → ℂ) (M : Matrix α α ℂ) (N : Matrix β β ℂ) :
    (Kz (β := β) v)ᴴ * (auxHom α β M * siteHom α β N) * Kz v = (star v ⬝ᵥ (M *ᵥ v)) • N := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, siteHom_mul_Kz, ← Matrix.mul_assoc (auxHom α β M),
    auxHom_mul_Kz, ← Matrix.mul_assoc, Kz_conj_mul, Matrix.smul_mul, Matrix.one_mul]

lemma Kz_smul (t : ℂ) (v : α → ℂ) : Kz (β := β) (t • v) = t • Kz v := by
  ext x c; simp [Kz]

end Kz

/-! ### Traces of partial traces and of compressions -/

lemma trace_ptrA {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) : trace (ptrA M) = (Fintype.card α : ℂ)⁻¹ * trace M := by
  simp only [Matrix.trace, diag_apply, ptrA, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The algebraic core of lem:coherent-channel. -/
lemma trace_diff_bound {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (V W : Matrix p q ℂ) (X : Matrix p p ℂ) (F : Matrix q q ℂ) {k : ℝ} (hk : 0 ≤ k)
    (hD : ∀ ψ, vn ((V - W) *ᵥ ψ) ≤ k * vn ψ) :
    ‖trace (Fᴴ * (Vᴴ * X * V - Wᴴ * X * W))‖ ≤ k * hn F * (hr (X * V) + hr (Xᴴ * W)) := by
  have e : Vᴴ * X * V - Wᴴ * X * W = (V - W)ᴴ * X * V + Wᴴ * X * (V - W) := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e, Matrix.mul_add, trace_add]
  refine (norm_add_le _ _).trans ?_
  have h1 : trace (Fᴴ * ((V - W)ᴴ * X * V)) = trace (((V - W) * F)ᴴ * (X * V)) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h2 : trace (Fᴴ * (Wᴴ * X * (V - W))) = star (trace (((V - W) * Fᴴ)ᴴ * (Xᴴ * W))) := by
    rw [← trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.trace_mul_comm Fᴴ]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, norm_star]
  have b1 := (norm_trace_le ((V - W) * F) (X * V)).trans
    (mul_le_mul_of_nonneg_right (hr_mul_le hk hD F) (hr_nonneg _))
  have b2 := (norm_trace_le ((V - W) * Fᴴ) (Xᴴ * W)).trans
    (mul_le_mul_of_nonneg_right (hr_mul_le hk hD Fᴴ) (hr_nonneg _))
  rw [hr_conjTranspose, hr_eq_hn] at b2
  rw [hr_eq_hn] at b1
  linarith

lemma hr_Kz_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (v : α → ℂ) (A : Matrix β β ℂ) : hr (Kz (β := β) v * A) ^ 2 = vn v ^ 2 * hr A ^ 2 := by
  rw [hr_sq, hr_sq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Kz v)ᴴ, Kz_conj_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, vn_sq_dot]
  have him : (star v ⬝ᵥ v).im = 0 := by
    rw [dotProduct, Complex.im_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; norm_cast
  rw [Complex.mul_re, him, zero_mul, sub_zero]

end Kpz.Lax
