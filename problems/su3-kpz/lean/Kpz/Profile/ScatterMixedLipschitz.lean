import Kpz.Profile.ScatterCrossRatio
import Kpz.Profile.ScatterCrossBound
import Kpz.Profile.ScatterRatioLipschitz

/-!
# A uniform polynomial modulus for the mixed trace

The loss is a single inverse power of the rapidity separation and
the tenth power of the common width. With first shift zero, the same
estimate remains valid for coincident rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

def mixedFactor (d : ℕ) : ℝ :=
  34*(spinFactor d)^2 * (((64 + 32*(d:ℝ))*d)+1)^4

lemma mixedFactor_nonneg (d : ℕ) : 0 ≤ mixedFactor d := by
  unfold mixedFactor
  positivity

lemma mixed_scalar {d s : ℕ} (hs : 1 ≤ s) {r : ℝ} :
    34*(spinFactor d * s * r)^2*((mixedDegree d s:ℝ)+1)^4 ≤
      mixedFactor d * s^10 * r^2 := by
  have hn : (mixedDegree d s:ℝ) ≤ (64+32*(d:ℝ))*d*s^2 := by
    exact_mod_cast mixedDegree_le d s hs
  have hle : (mixedDegree d s:ℝ)+1 ≤ ((64+32*(d:ℝ))*d+1)*s^2 := by
    have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    nlinarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 4)
    (by positivity)).trans_eq (by unfold mixedFactor; ring)

namespace RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d] {ε u v x y b : ℝ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

include hs in
theorem crossingTrace_lipschitz (hb : |b| < 1)
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hu : StripSeparation ε u v b) {q : Mat (Fin d)}
    (htr : trace q = 0) :
    ‖R.crossingTrace ha₀ ha u v b x q - R.crossingTrace ha₀ ha u v b y q‖ ≤
      mixedFactor d * s^10 * ‖q‖^2 * |x-y| / ε := by
  have H := R.crossingTrace_ratio ha₀ ha he hu hb q
  refine (H.lipschitz he₁ (fun t ht =>
    R.crossingTrace_bound ha₀ ha hs hb (abs_lt.mpr ht) u v htr) hx hy).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mixed_scalar hs) (abs_nonneg _)) he.le

end RectangleModule

theorem mixed_lipschitz (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (a s : ℕ) (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (_hs : 1 ≤ s)
      (u v x y ε : ℝ) (_hx : x ∈ Ico 0 1) (_hy : y ∈ Ico 0 1)
      (_he : 0 < ε) (_he₁ : ε ≤ 1) (_hu : ε ≤ |u-v|)
      (q : Mat (Fin d)) (_htr : trace q = 0),
      let K := fun b t => R.crossingTrace ha₀ ha u v b t q
      ‖K x x - K x y - (K y x - K y y)‖ ≤ C * s^10 * ‖q‖^2 * |x-y| / ε := by
  refine ⟨1+2*mixedFactor d,by linarith [mixedFactor_nonneg d],?_⟩
  intro ι _ _ _ a s R ha₀ ha hs u v x y ε hx hy he he₁ hu q htr
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hy' : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  have h₁ := R.crossingTrace_lipschitz ha₀ ha hs (u := u) (v := v) hx' hx hy he he₁ (Or.inl hu) htr
  have h₂ := R.crossingTrace_lipschitz ha₀ ha hs (u := u) (v := v)
    hy' hx hy he he₁ (Or.inl hu) htr
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_div, ← add_mul, ← add_mul, ← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : mixedFactor d + mixedFactor d ≤ 1 + 2*mixedFactor d) (by positivity))
      (sq_nonneg _)) (abs_nonneg _)) he.le

end Kpz.Profile.Scatter
