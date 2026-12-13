module

public import Kpz.Profile.WaveSquareMarginal

/-!
# Probing an inverse projection

Apply the adjoint of the left inverse to a uniform direction. Its squared
length is the reciprocal column distance after a fixed change of basis.
All formulas, including the identity for the Gram matrix of the adjoint
inverse, use zero on singular matrices.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {n p d : ℕ}

def dual (A : Matrix (Fin n) (Fin p) ℂ) : Matrix (Fin n) (Fin p) ℂ := A * (Aᴴ*A)⁻¹

lemma dual_gram (A : Matrix (Fin n) (Fin p) ℂ) :
    (dual A)ᴴ * dual A = (Aᴴ*A)⁻¹ := by
  rw [dual,conjTranspose_mul,conjTranspose_nonsing_inv,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A]
  by_cases h : IsUnit (Aᴴ*A).det
  · rw [Matrix.mul_nonsing_inv _ h,Matrix.mul_one]
  rw [nonsing_inv_apply_not_isUnit _ h,Matrix.zero_mul]

lemma dual_turn (A : Matrix (Fin n) (Fin p) ℂ) (U : Group p) :
    dual (A * U.val) = dual A * U.val := by
  rw [dual,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc U.valᴴ Aᴴ A,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv (unit U),Matrix.inv_eq_right_inv (unit U),
    ← Matrix.mul_assoc,Matrix.mul_assoc A U.val,show U.val * U.valᴴ = 1 from U.property.2,
    Matrix.mul_one,← Matrix.mul_assoc,dual]

def score (A : Matrix (Fin n) (Fin p) ℂ) (i : Fin p) (U : Group p) : ℝ :=
  ∑ j, ‖(A *ᵥ U.val.col i) j‖^2

lemma dual_score (A : Matrix (Fin n) (Fin p) ℂ) (i : Fin p) (U : Group p) :
    score (dual A) i U = (gramValue (A * U.val) i)⁻¹ := by
  have he := congrArg Complex.re (Angular.vector_energy ((dual (A * U.val)).col i))
  rw [Complex.ofReal_re] at he
  change (((dual (A * U.val))ᴴ * dual (A * U.val)) i i).re = _ at he
  rw [dual_gram,dual_turn] at he
  rw [gramValue,inv_inv]
  exact he.symm

theorem inverse_score (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) (hn : p ≤ n) (hd : n ≤ d)
    (i : Fin p) (U : Group p) :
    ∃ Y : Group d → ℝ, BetaLaw (haar d) Y (n-p+1) (d-p+1) ∧
      ∀ᵐ G ∂haar d, score (dual (overlap W V G)) i U = (Y G)⁻¹ := by
  refine ⟨_,inverse_overlap W (V * U.val) hw (product hv (unit U)) hn hd i,?_⟩
  filter_upwards with G
  rw [dual_score]
  simp only [overlap,Matrix.mul_assoc]

theorem direct_score (W : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin p) ℂ)
    (hw : Wᴴ * W = 1) (hv : Vᴴ * V = 1) (hn : 0 < n) (i : Fin p) (U : Group p) :
    BetaLaw (haar d) (fun G => score (overlap W V G) i U) n d := by
  have hx : ∑ t, ‖(V *ᵥ U.val.col i) t‖^2 = 1 := by
    rw [isometry_norm hv,column_law U.val (unit U)]
  simpa only [score,overlap,mulVec_mulVec] using
    BetaLaw.of_isometry (vector _ hx) W hw hn

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
