import Kpz.Profile.ScatterEdgeFactor

/-!
# A unitary formula extending to the fusion endpoint

The scalar denominator is the modulus of the quadratic in one
conjugate argument. The real part of the numerator is affine in Z².
The other terms are skew-Hermitian and anticommute, so their squares
give a polynomial in Z² as well.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Z Y H : Matrix ι ι ℂ} {t r : ℝ}

def upperPoint (u t : ℝ) := (u : ℂ) + Complex.I * ((t : ℂ) / 2)
def pairDen (r u t : ℝ) := ‖upperPoint u t ^ 2 + (r : ℂ)^2‖

lemma upper_real (r u t : ℝ) :
    (upperPoint u t ^ 2 + (r : ℂ)^2).re = u^2 + r^2 - t^2/4 := by
  simp [upperPoint, sq, Complex.mul_re, Complex.mul_im]
  ring

lemma pairDen_sq (r u t : ℝ) :
    pairDen r u t ^ 2 = (u^2 + r^2 - t^2/4)^2 + (u*t)^2 := by
  rw [pairDen, Complex.sq_norm, Complex.normSq_apply, upper_real]
  simp [upperPoint, sq, Complex.mul_re, Complex.mul_im]
  ring

lemma pairDen_lower (r u t : ℝ) : u^2 + r^2 - t^2/4 ≤ pairDen r u t := by
  rw [← upper_real]
  exact Complex.re_le_norm _

lemma pairDen_pos (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) : 0 < pairDen r u t := by
  refine lt_of_lt_of_le ?_ (pairDen_lower r u t)
  nlinarith [sq_abs t, abs_nonneg t, sq_nonneg u]

def fusionEdge (Z Y : Matrix ι ι ℂ) (t : ℝ) := cfc (edgeFactor t) Z * Y

lemma fusionEdge_skew (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian) (hY : Y.IsHermitian)
    (t : ℝ) : (fusionEdge Z Y t)ᴴ = -fusionEdge Z Y t := by
  have he : (cfc (edgeFactor t) Z)ᴴ = cfc (edgeFactor t) Z := IsSelfAdjoint.cfc
  rw [fusionEdge, conjTranspose_mul, hY.eq, he]
  rw [edge_anticommutation ha hZ t, neg_neg]

lemma fusionEdge_anti (ha : Z * Y = -(Y * Z)) (t : ℝ) :
    Z * fusionEdge Z Y t = -(fusionEdge Z Y t * Z) := by
  rw [fusionEdge, ← Matrix.mul_assoc, ← ((Commute.refl Z).cfc_real (edgeFactor t)).eq,
    Matrix.mul_assoc, ha, Matrix.mul_neg, Matrix.mul_assoc]

lemma fusionEdge_square (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian) (hg : AwayFromZero Z)
    (hs : Z * Z + Y * Y = ((2 * (r : ℂ))^2) • 1) (ht : |t| ≤ 1) :
    fusionEdge Z Y t * fusionEdge Z Y t =
      -((Z * Z - ((t : ℂ)^2) • 1) * (((2 * (r : ℂ))^2) • 1 - Z * Z)) := by
  have hy : Y * Y = ((2 * (r : ℂ))^2) • 1 - Z * Z :=
    eq_sub_of_add_eq (add_comm _ _ |>.trans hs)
  rw [fusionEdge, Matrix.mul_assoc, ← Matrix.mul_assoc Y, ← neg_eq_iff_eq_neg.mpr
    (edge_anticommutation ha hZ t), Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, edge_square_matrix hZ hg ht, Matrix.mul_assoc, hy]

def fusionEven (Z : Matrix ι ι ℂ) (r u t : ℝ) :=
  (((u^2 + t^2 / 4 + r^2 : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) - (1/2 : ℂ) • (Z * Z)

def fusionOdd (Z H : Matrix ι ι ℂ) (u : ℝ) :=
  (Complex.I * (u : ℂ)) • Z + (1/2 : ℂ) • H

lemma fusionOdd_skew (hZ : Z.IsHermitian) (hh : Hᴴ = -H) (u : ℝ) :
    (fusionOdd Z H u)ᴴ = -fusionOdd Z H u := by
  simp only [fusionOdd, conjTranspose_add, conjTranspose_smul, hZ.eq, hh, Complex.star_def,
    map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  module

lemma fusionEven_hermitian (hZ : Z.IsHermitian) (r u t : ℝ) :
    (fusionEven Z r u t)ᴴ = fusionEven Z r u t := by
  simp [fusionEven, conjTranspose_smul, hZ.eq]

lemma fusion_parity_commutes (ha : Z * H = -(H * Z)) (r u t : ℝ) :
    Commute (fusionEven Z r u t) (fusionOdd Z H u) := by
  have h₁ : Commute (Z * Z) H := by
    rw [commute_iff_eq, Matrix.mul_assoc, ha, Matrix.mul_neg, ← Matrix.mul_assoc, ha,
      Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have h₂ : Commute (Z * Z) Z := (Commute.refl Z).mul_left (Commute.refl Z)
  exact ((Commute.one_left _).smul_left _).sub_left
    (((h₂.smul_right _).add_right (h₁.smul_right _)).smul_left _)

lemma fusionOdd_square (ha : Z * H = -(H * Z)) (u : ℝ) :
    fusionOdd Z H u * fusionOdd Z H u =
      (-((u : ℂ)^2)) • (Z * Z) + (1/4 : ℂ) • (H * H) := by
  simp only [fusionOdd, Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm, ha, smul_neg]
  have hi : Complex.I * (u : ℂ) * (Complex.I * (u : ℂ)) = -((u : ℂ)^2) := by
    rw [← sq, mul_pow, Complex.I_sq, neg_one_mul]
  rw [hi]
  module

end Kpz.Profile.Scatter
