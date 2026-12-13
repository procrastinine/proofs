import Kpz.Profile.ScatterGapShift
import Kpz.Profile.ScatterGapDecay
import Kpz.Profile.ScatterFusionRTT
import Kpz.Profile.ScatterPairEstimate
import Kpz.Profile.ScatterProductPair

/-!
# Quadratic relations for the paired gate

The common spectral translation is imaginary for real rapidity.
After this translation the two coefficients in the quadratic relation
are bounded by the first and second powers of a common scale.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d a s : ℕ} [NeZero d]

lemma pairDen_upper {r t : ℝ} (hr : 1 ≤ r) (ht : |t| ≤ 1) (u : ℝ) :
    pairDen r u t ≤ (2 * (r + |u|))^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have he : ‖upperPoint u t‖ ≤ |u| + r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hu := abs_nonneg u
  nlinarith [mul_nonneg hu (show 0 ≤ r by linarith),
    pow_le_pow_left₀ (norm_nonneg _) he 2]

lemma gateTensor_unit (G : Gate ι d) : (gateTensor G)ᴴ * gateTensor G = 1 := by
  apply flatten.injective
  rw [map_mul, ← flatten_adjoint, gateTensor, AlgEquiv.apply_symm_apply, map_one, G.unit_left]

namespace RectangleModule

variable (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {t : ℝ} (ht : |t| ≤ 1)

include ha₀ ha ht in
lemma closed_RTT : RTT R.pairZ (R.fusionConstant t) := by
  rcases ht.eq_or_lt with he|he
  · have hsq : t^2 = (1:ℝ)^2 := by rw [← sq_abs t, he]
    have h : edgeFactor t = edgeFactor 1 := by funext z; rw [edgeFactor, edgeFactor, hsq]
    have h₁ : R.fusionConstant t = R.fusionConstant 1 := by
      simp only [fusionConstant, fusionNumerator, fusionEven, fusionEdge, hsq, h]
    rw [h₁]
    exact R.endpoint_RTT ha₀ ha
  exact R.interior_RTT ha₀ ha he

lemma paired_translate (u : ℝ) :
    gateTensor (R.pairedAsGate ha₀ ha hs u t ht) =
      -((pairDen (halfWidth a s) u t : ℂ)⁻¹) •
        RTT.translated R.pairZ (R.fusionConstant t) (-(Complex.I * (u:ℂ))) := by
  apply flatten.injective
  rw [gateTensor, AlgEquiv.apply_symm_apply, map_smul, RTT.translated, map_add, map_add,
    fusionConstant, AlgEquiv.apply_symm_apply, map_smul, map_smul, map_one, ← totalSpin,
    neg_smul, ← smul_neg]
  apply congrArg ((pairDen (halfWidth a s) u t : ℂ)⁻¹ • ·)
  simp only [fusionNumerator, fusionEven, fusionOdd, neg_sq, mul_pow, Complex.I_sq]
  push_cast
  module

include ha in
lemma totalSpin_norm : ‖R.totalSpin‖ ≤ 2 * halfWidth a s := by
  rw [totalSpin, pairZ, map_add, two_mul]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (R.pairB_norm ha).le)
  apply scalar_square_norm
  · rw [Matrix.IsHermitian, flatten_adjoint, twoPoint_adjoint (R.pairA_quadratic ha.le)]
  · rw [← map_mul, (R.pairA_quadratic ha.le).square, map_smul, map_one]
  unfold halfWidth
  positivity

def shiftedSpin (u : ℝ) := R.pairZ + (2 * -(Complex.I * (u:ℂ))) • 1

theorem paired_quadratic (u : ℝ) :
    Quadratic (gateTensor (R.pairedAsGate ha₀ ha hs u t ht)) (R.shiftedSpin u)
      (pairDen (halfWidth a s) u t) (2 * (halfWidth a s + |u|)) := by
  have hr := width_ge_one ha₀ hs
  have hp := pairDen_pos hr ht u
  have h := (R.closed_RTT ha₀ ha ht).translate (-(Complex.I * (u:ℂ)))
  have hw := h.normalized hp (R.paired_translate ha₀ ha hs ht u)
  refine ⟨gateTensor_unit _, ?_, hp.le, pairDen_upper hr ht u, ?_, hw.1, hw.2⟩
  · linarith [abs_nonneg u]
  rw [shiftedSpin, map_add, map_smul, map_one]
  refine (norm_add_le _ _).trans ((add_le_add (R.totalSpin_norm ha) (le_refl _)).trans ?_)
  rw [norm_smul, norm_one, mul_one, norm_mul, Complex.norm_ofNat, norm_neg,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith

end RectangleModule

end Kpz.Profile.Scatter
