module

public import Mbl.Sun.Analytic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Spectral averaging for a positive matrix pencil

For a Hermitian matrix A, a positive semidefinite matrix B and any vector u,
the imaginary part of the resolvent of A − h B at a positive height, tested
on B u, has total mass at most π times the expectation of B in u.
The bound is independent of the dimension and the height. The matrix B can
have a kernel. This is the analytic step in the estimate for the transfer of
spectral weight when a new spin is coupled to the previous system.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory
open scoped Interval Matrix.Norms.L2Operator ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex pencil, with the spectral parameter absorbed into A. -/
def pencil (A B : Matrix ι ι ℂ) (w : ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  A - z • B - ((w : ℂ) * I) • (1 : Matrix ι ι ℂ)

/-- The scalar resolvent tested on v. -/
def response (A B : Matrix ι ι ℂ) (w : ℝ) (v : ι → ℂ) (z : ℂ) : ℂ :=
  star v ⬝ᵥ ((pencil A B w z)⁻¹ *ᵥ v)

variable {A B : Matrix ι ι ℂ} {z : ℂ} {w : ℝ}

private def size (x : ι → ℂ) := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖


omit [DecidableEq ι] in
private lemma size_nonneg (x : ι → ℂ) : 0 ≤ size x := norm_nonneg _

omit [DecidableEq ι] in
private lemma size_eq (x : ι → ℂ) : (star x ⬝ᵥ x) = ((size x : ℝ) : ℂ) ^ 2 := by
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at he
  exact he

omit [DecidableEq ι] in
private lemma cs (x y : ι → ℂ) : ‖star x ⬝ᵥ y‖ ≤ size x * size y := by
  have he := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at he
  exact he

private lemma imag_estimate (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hz : 0 ≤ z.im) (x : ι → ℂ) :
    w * (size x)^2 ≤ -(star x ⬝ᵥ (pencil A B w z *ᵥ x)).im := by
  have h₁ : (star x ⬝ᵥ A *ᵥ x).im = 0 := hA.im_star_dotProduct_mulVec_self _
  have h₂ : (star x ⬝ᵥ B *ᵥ x).im = 0 := hB.isHermitian.im_star_dotProduct_mulVec_self _
  have h₃ : 0 ≤ (star x ⬝ᵥ B *ᵥ x).re := hB.re_dotProduct_nonneg _
  simp only [pencil, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, size_eq, ← ofReal_pow, sub_im, mul_im,
    ofReal_im, ofReal_re, I_re, I_im, h₁, h₂]
  nlinarith [mul_nonneg h₃ hz]

theorem pencil_isUnit (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) : IsUnit (pencil A B w z) := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y he
  have hh := imag_estimate (w := w) hA hB hz (x - y)
  rw [mulVec_sub, he, sub_self, dotProduct_zero, zero_im, neg_zero] at hh
  have hzero : size (x - y) = 0 := by
    by_contra h
    exact (not_lt_of_ge hh) (mul_pos hw (sq_pos_of_ne_zero h))
  have hh' := norm_eq_zero.mp hzero
  have hh'' := congrArg (WithLp.ofLp (p := 2)) hh'
  exact sub_eq_zero.mp (by simpa using hh'')

lemma pencil_solve (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) (v : ι → ℂ) :
    pencil A B w z *ᵥ ((pencil A B w z)⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (pencil_isUnit hA hB hw hz)), one_mulVec]

private lemma size_solve (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) (v : ι → ℂ) :
    size ((pencil A B w z)⁻¹ *ᵥ v) ≤ size v / w := by
  let x := (pencil A B w z)⁻¹ *ᵥ v
  have hx := imag_estimate (w := w) hA hB hz x
  have hs : pencil A B w z *ᵥ x = v := pencil_solve hA hB hw hz v
  rw [hs] at hx
  have hb := hx.trans ((neg_le_abs _).trans ((abs_im_le_norm _).trans (cs x v)))
  change size x ≤ size v / w
  rw [le_div_iff₀ hw]
  rcases (size_nonneg x).eq_or_lt with he | hp
  · rw [← he, zero_mul]; exact size_nonneg _
  exact le_of_mul_le_mul_left (by nlinarith : size x * (size x * w) ≤ size x * size v) hp

lemma response_im_nonneg (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) (v : ι → ℂ) : 0 ≤ (response A B w v z).im := by
  have h := imag_estimate (w := w) hA hB hz ((pencil A B w z)⁻¹ *ᵥ v)
  rw [pencil_solve hA hB hw hz, star_dotProduct, Complex.star_def,
      conj_im, neg_neg] at h
  exact (mul_nonneg hw.le (sq_nonneg _)).trans h

private def testMap (v : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun M := star v ⬝ᵥ (M *ᵥ v)
  map_add' M N := by simp only [add_mulVec, dotProduct_add]
  map_smul' a M := by simp only [smul_mulVec, dotProduct_smul]; rfl

theorem response_differentiableAt (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) (v : ι → ℂ) :
    DifferentiableAt ℂ (response A B w v) z := by
  have hp : DifferentiableAt ℂ (pencil A B w) z := by
    unfold pencil
    fun_prop
  have hi : DifferentiableAt ℂ (fun x => (pencil A B w x)⁻¹) z := by
    simp only [nonsing_inv_eq_ringInverse]
    exact hp.inverse (pencil_isUnit hA hB hw hz)
  exact (testMap v).toContinuousLinearMap.differentiableAt.comp z hi


private lemma leading_term (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (hz : 0 ≤ z.im) (u : ι → ℂ) :
    let T := pencil A B w 0
    let v := T *ᵥ u
    z * (z * response A B w (B *ᵥ u) z + star u ⬝ᵥ B *ᵥ u) =
      star (Tᴴ *ᵥ u) ⬝ᵥ ((pencil A B w z)⁻¹ *ᵥ v) - star u ⬝ᵥ v := by
  intro T v
  let M := pencil A B w z
  have hM : IsUnit M.det := (isUnit_iff_isUnit_det _).mp (pencil_isUnit hA hB hw hz)
  have hT : T = M + z • B := by
    unfold T M pencil
    rw [zero_smul]
    abel
  have id₁ : z • (M⁻¹ *ᵥ B *ᵥ u) + u = M⁻¹ *ᵥ v := by
    unfold v
    rw [hT, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
        mulVec_mulVec u M⁻¹ M, nonsing_inv_mul _ hM, one_mulVec, add_comm]
  have id₂ : z • (B *ᵥ (M⁻¹ *ᵥ v)) = T *ᵥ (M⁻¹ *ᵥ v) - v := by
    rw [hT, add_mulVec, smul_mulVec, mulVec_mulVec v M, mul_nonsing_inv _ hM, one_mulVec]
    abel
  have h₁ := congrArg (fun x => star (B *ᵥ u) ⬝ᵥ x) id₁
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, star_mulVec,
    hB.isHermitian.eq, ← dotProduct_mulVec] at h₁
  have h₂ := congrArg (fun x => star u ⬝ᵥ x) id₂
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul] at h₂
  change z * (z * (star (B *ᵥ u) ⬝ᵥ M⁻¹ *ᵥ B *ᵥ u) + _) =
    star (Tᴴ *ᵥ u) ⬝ᵥ (M⁻¹ *ᵥ v) - _
  rw [star_mulVec, hB.isHermitian.eq, ← dotProduct_mulVec, h₁, h₂,
      star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

omit [DecidableEq ι] in
private lemma real_of_hermitian (hB : B.IsHermitian) (u : ι → ℂ) :
    ((star u ⬝ᵥ B *ᵥ u).re : ℂ) = star u ⬝ᵥ B *ᵥ u := by
  apply Complex.ext
  · exact ofReal_re _
  · exact (hB.im_star_dotProduct_mulVec_self u).symm

/-- Spectral averaging with constant π for an arbitrary positive semidefinite
coefficient matrix, without invertibility or any simplicity hypothesis. -/
theorem resolvent_average (hA : A.IsHermitian) (hB : B.PosSemidef)
    (hw : 0 < w) (u : ι → ℂ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (response A B w (B *ᵥ u) x).im) ≤
      Real.pi * (star u ⬝ᵥ B *ᵥ u).re := by
  let T := pencil A B w 0
  let v := T *ᵥ u
  let C := size (Tᴴ *ᵥ u) * (size v / w) + size u * size v
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (size_nonneg _)
    (div_nonneg (size_nonneg _) hw.le)) (mul_nonneg (size_nonneg _) (size_nonneg _))
  have hu : 0 ≤ (star u ⬝ᵥ B *ᵥ u).re := hB.re_dotProduct_nonneg u
  refine im_integral_le_pi hu hC
    (fun z hz => response_differentiableAt hA hB hw hz _)
    (fun x => response_im_nonneg hA hB hw (by simp) _) ?_ hab
  intro z hz
  rw [real_of_hermitian hB.isHermitian u, ← norm_mul, leading_term hA hB hw hz]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (cs _ _))
  exact (cs _ _).trans (mul_le_mul_of_nonneg_left (size_solve hA hB hw hz v)
    (size_nonneg _))

end Mbl.Sun

