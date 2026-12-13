import Kpz.Profile.ScatterFusionAlgebra

/-!
# Unitarity on the closed strip

The explicit formula is unitary whenever the two centered rectangular
spins have the same quadratic radius at least one. The argument includes
the endpoint, even though the exchange metric can be singular there.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Z Y H : Matrix ι ι ℂ} {t r : ℝ}

def fusionNumerator (Z Y : Matrix ι ι ℂ) (r u t : ℝ) :=
  fusionEven Z r u t + fusionOdd Z (fusionEdge Z Y t) u

def fusionGate (Z Y : Matrix ι ι ℂ) (r u t : ℝ) :=
  ((pairDen r u t : ℂ)⁻¹) • fusionNumerator Z Y r u t

lemma fusion_polynomial (Z : Matrix ι ι ℂ) (r u t : ℝ) :
    fusionEven Z r u t * fusionEven Z r u t -
      ((-((u : ℂ)^2)) • (Z * Z) + (1/4 : ℂ) •
      (-((Z * Z - ((t : ℂ)^2) • 1) * (((2 * (r : ℂ))^2) • 1 - Z * Z)))) =
      ((pairDen r u t : ℂ)^2) • 1 := by
  rw [← Complex.ofReal_pow (pairDen r u t), pairDen_sq]
  simp only [fusionEven, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  push_cast
  module

lemma fusion_norm_identity (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian)
    (hY : Y.IsHermitian) (hg : AwayFromZero Z)
    (hs : Z * Z + Y * Y = ((2 * (r : ℂ))^2) • 1) (ht : |t| ≤ 1) (u : ℝ) :
    (fusionNumerator Z Y r u t)ᴴ * fusionNumerator Z Y r u t =
      ((pairDen r u t : ℂ)^2) • 1 := by
  have hh := fusionEdge_anti ha t
  rw [fusionNumerator, conjTranspose_add, fusionEven_hermitian hZ,
    fusionOdd_skew hZ (fusionEdge_skew ha hZ hY t), Matrix.add_mul, Matrix.neg_mul,
    Matrix.mul_add, Matrix.mul_add, (fusion_parity_commutes hh r u t).eq,
    fusionOdd_square hh, fusionEdge_square ha hZ hg hs ht, ← fusion_polynomial Z r u t]
  abel

theorem fusionGate_unitary (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian)
    (hY : Y.IsHermitian) (hg : AwayFromZero Z)
    (hs : Z * Z + Y * Y = ((2 * (r : ℂ))^2) • 1) (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) :
    (fusionGate Z Y r u t)ᴴ * fusionGate Z Y r u t = 1 := by
  have hn : (pairDen r u t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pairDen_pos hr ht u).ne'
  rw [fusionGate, conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
    smul_mul_smul_comm, fusion_norm_identity ha hZ hY hg hs ht, smul_smul,
    show (pairDen r u t : ℂ)⁻¹ * (pairDen r u t : ℂ)⁻¹ * (pairDen r u t : ℂ)^2 = 1 by
      field_simp, one_smul]

end Kpz.Profile.Scatter
