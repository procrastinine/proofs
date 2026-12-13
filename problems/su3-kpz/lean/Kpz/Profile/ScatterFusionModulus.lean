import Kpz.Profile.ScatterFusionGate

/-!
# A modulus of continuity independent of the matrix size

The odd function on the total spin is one-half Hölder in the squared
shift. The numerator has a scalar norm equal to its denominator, so
normalizing costs at most twice the relative change in the numerator.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

lemma edgeFactor_modulus {z : ℝ} (hz : 1 ≤ |z|) (t s : ℝ) :
    |edgeFactor t z - edgeFactor s z| ≤ Real.sqrt |t^2 - s^2| := by
  have hn : z ≠ 0 := abs_pos.mp (by linarith)
  rw [edgeFactor, edgeFactor, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left (Real.abs_sqrt_sub_sqrt_le _ _) (abs_nonneg z)).trans ?_
  rw [← Real.sqrt_sq_eq_abs z, ← Real.sqrt_mul (sq_nonneg z), ← abs_of_nonneg (sq_nonneg z),
    ← abs_mul, abs_of_nonneg (sq_nonneg z), show z^2 * (1 - t^2 / z^2 - (1 - s^2 / z^2)) = s^2 - t^2 by field_simp; ring,
    abs_sub_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Z Y A B : Matrix ι ι ℂ} {r t s : ℝ}

lemma edge_operator_modulus (hZ : Z.IsHermitian) (hg : AwayFromZero Z) (t s : ℝ) :
    ‖cfc (edgeFactor t) Z - cfc (edgeFactor s) Z‖ ≤ Real.sqrt |t^2 - s^2| := by
  rw [← cfc_sub (edgeFactor t) (edgeFactor s) Z
    (Matrix.finite_real_spectrum.continuousOn _) (Matrix.finite_real_spectrum.continuousOn _)]
  apply norm_cfc_le (Real.sqrt_nonneg _)
  intro z hz
  rw [hZ.spectrum_real_eq_range_eigenvalues] at hz
  obtain ⟨i, rfl⟩ := hz
  have hv := hZ.mulVec_eigenvectorBasis i
  have hn := (WithLp.ofLp_eq_zero 2).ne.mpr (hZ.eigenvectorBasis.orthonormal.ne_zero i)
  have hs := hg _ hn (hZ.eigenvalues i) (by rw [Complex.coe_smul]; exact hv)
  rw [Real.norm_eq_abs]
  exact edgeFactor_modulus hs t s

lemma unitary_norm (hA : Aᴴ * A = 1) : ‖A‖ = 1 := by
  have he := CStarRing.norm_star_mul_self (x := A)
  rw [Matrix.star_eq_conjTranspose, hA, norm_one] at he
  nlinarith [norm_nonneg A]

lemma normalized_distance (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    t * ‖A - B‖ ≤ 2 * ‖(t : ℂ) • A - (s : ℂ) • B‖ := by
  have hn := abs_norm_sub_norm_le ((t : ℂ) • A) ((s : ℂ) • B)
  rw [norm_smul, norm_smul, unitary_norm hA, unitary_norm hB, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht,
    abs_of_nonneg hs, mul_one, mul_one] at hn
  have he := norm_sub_le ((t : ℂ) • A - (s : ℂ) • B) (((t : ℂ) - s) • B)
  rw [sub_smul, sub_sub_sub_cancel_right, ← smul_sub, ← sub_smul, norm_smul, norm_smul, unitary_norm hB,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ht, mul_one] at he
  linarith

lemma fusionNumerator_sub (Z Y : Matrix ι ι ℂ) (r u t s : ℝ) :
    fusionNumerator Z Y r u t - fusionNumerator Z Y r u s =
      (((t^2 - s^2) / 4 : ℝ) : ℂ) • 1 +
        (1/2 : ℂ) • ((cfc (edgeFactor t) Z - cfc (edgeFactor s) Z) * Y) := by
  rw [fusionNumerator, fusionNumerator, fusionEven, fusionEven, fusionOdd, fusionOdd,
    fusionEdge, fusionEdge, Matrix.sub_mul]
  push_cast
  module

lemma fusionNumerator_modulus (hZ : Z.IsHermitian) (hg : AwayFromZero Z) (hY : ‖Y‖ ≤ 2*r)
    (ht : |t| ≤ 1) (hs : |s| ≤ 1) (u : ℝ) :
    ‖fusionNumerator Z Y r u t - fusionNumerator Z Y r u s‖ ≤
      (r + 1/4) * Real.sqrt |t^2 - s^2| := by
  have hs' : |t^2 - s^2| ≤ 1 := abs_le.mpr (by
    constructor <;> nlinarith [sq_abs s, sq_abs t, abs_nonneg s, abs_nonneg t,
      sq_nonneg t, sq_nonneg s])
  have hs'' : |t^2-s^2| ≤ Real.sqrt |t^2-s^2| :=
    Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg (t^2-s^2)])
  have he := (norm_mul_le (cfc (edgeFactor t) Z - cfc (edgeFactor s) Z) Y).trans
    (mul_le_mul (edge_operator_modulus hZ hg t s) hY (norm_nonneg _) (Real.sqrt_nonneg _))
  rw [fusionNumerator_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), norm_div, norm_one]
  norm_num
  linarith

end Kpz.Profile.Scatter
