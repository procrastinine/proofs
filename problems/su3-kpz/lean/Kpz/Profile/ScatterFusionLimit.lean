import Kpz.Profile.ScatterFusionModulus
import Kpz.Profile.ScatterFusionSimilarity

/-!
# Operator-norm control at fusion

For every height and positive width, the unitary gates have modulus
at most 4/r times the square root of the change in the squared shift.
Here r is half the sum of height and width. The bound is uniform in
the common real rapidity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Z Y A : Matrix ι ι ℂ} {r t b : ℝ}

lemma pairDen_normalizes (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) (Z Y : Matrix ι ι ℂ) :
    (pairDen r u t : ℂ) • fusionGate Z Y r u t = fusionNumerator Z Y r u t := by
  rw [fusionGate, smul_smul, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (pairDen_pos hr ht u).ne'), one_smul]

lemma fusionGate_modulus (ha : Z * Y = -(Y * Z)) (hZ : Z.IsHermitian)
    (hY : Y.IsHermitian) (hg : AwayFromZero Z)
    (hs : Z * Z + Y * Y = ((2 * (r : ℂ))^2) • 1) (hy : ‖Y‖ ≤ 2*r)
    (hr : 1 ≤ r) (ht : |t| ≤ 1) (hb : |b| ≤ 1) (u : ℝ) :
    ‖fusionGate Z Y r u t - fusionGate Z Y r u b‖ ≤
      (4 / r) * Real.sqrt |t^2 - b^2| := by
  have hp := pairDen_pos hr ht u
  have hn := normalized_distance (fusionGate_unitary ha hZ hY hg hs hr ht u)
    (fusionGate_unitary ha hZ hY hg hs hr hb u) hp.le (pairDen_pos hr hb u).le
  rw [pairDen_normalizes hr ht, pairDen_normalizes hr hb] at hn
  apply le_of_mul_le_mul_left _ hp
  refine (hn.trans (mul_le_mul_of_nonneg_left
    (fusionNumerator_modulus hZ hg hy ht hb u) (by norm_num))).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < r)]
  nlinarith [pairDen_lower r u t, sq_nonneg u, sq_abs t, abs_nonneg t]

lemma scalar_square_norm (hA : A.IsHermitian) (hs : A * A = ((r : ℂ)^2) • 1)
    (hr : 0 ≤ r) : ‖A‖ = r := by
  have he := CStarRing.norm_star_mul_self (x := A)
  rw [Matrix.star_eq_conjTranspose, hA.eq, hs, norm_smul, norm_one, mul_one,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at he
  nlinarith [norm_nonneg A]

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)

lemma relativeSpin_norm (ha : a ≤ d) : ‖R.relativeSpin‖ ≤ 2 * halfWidth a s := by
  have hr : 0 ≤ halfWidth a s := by unfold halfWidth; positivity
  rw [relativeSpin, pairY, map_sub, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · apply scalar_square_norm _ _ hr
    · rw [Matrix.IsHermitian, flatten_adjoint, twoPoint_adjoint (R.pairA_quadratic ha)]
    rw [← map_mul, (R.pairA_quadratic ha).square, map_smul, map_one]
  apply scalar_square_norm _ _ hr
  · rw [Matrix.IsHermitian, flatten_adjoint, twoPoint_adjoint (R.pairB_quadratic ha)]
  rw [← map_mul, (R.pairB_quadratic ha).square, map_smul, map_one]

theorem pairedGate_modulus (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (ht : |t| ≤ 1) (hb : |b| ≤ 1) (u : ℝ) :
    ‖R.pairedGate u t - R.pairedGate u b‖ ≤
      (4 / halfWidth a s) * Real.sqrt |t^2 - b^2| :=
  fusionGate_modulus (R.anticommutation ha.le) (R.total_hermitian ha.le)
    (R.relative_hermitian ha.le) (R.total_gap ha₀ ha) (R.rectangular_square ha.le)
    (R.relativeSpin_norm ha.le) (width_ge_one ha₀ hs) ht hb u

theorem pairedGate_endpoint (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
    (ht : |t| ≤ 1) (u : ℝ) :
    ‖R.pairedGate u t - R.pairedGate u 1‖ ≤
      (4 / halfWidth a s) * Real.sqrt (1 - t^2) := by
  have h := R.pairedGate_modulus ha₀ ha hs ht (b := 1) (by simp) u
  rwa [one_pow, abs_sub_comm, abs_of_nonneg
    (show 0 ≤ 1-t^2 by nlinarith [sq_abs t, abs_nonneg t])] at h

end RectangleModule

end Kpz.Profile.Scatter
