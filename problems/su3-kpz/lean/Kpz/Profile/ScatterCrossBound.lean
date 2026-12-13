import Kpz.Profile.ScatterCrossTrace
import Kpz.Profile.ScatterGapCharge
import Kpz.Profile.ScatterFusionModulus

/-!
# A size bound for the mixed charge trace

Although the individual exchanges can become large near the edge
of the strip, their product in the physical metric is unitary. The
absolute value of the trace is thus bounded by the squared size of
one pair charge, uniformly over both shifts and rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

lemma aux_norm_le (Q : Mat ι) : ‖auxHom ι ι Q‖ ≤ ‖Q‖ := by
  let f : Mat ι →⋆ₐ[ℂ] Mat (ι × ι) :=
    { auxHom ι ι with map_star' := fun x => (conjTranspose_auxHom x).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f Q

lemma site_norm_le (Q : Mat ι) : ‖siteHom ι ι Q‖ ≤ ‖Q‖ := by
  let f : Mat ι →⋆ₐ[ℂ] Mat (ι × ι) :=
    { siteHom ι ι with map_star' := fun x => (conjTranspose_siteHom x).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f Q

lemma crossed_trace_norm {W : Mat (ι × ι)} (hw : Wᴴ*W = 1) (Q : Mat ι) :
    ‖tauA (Wᴴ * auxHom ι ι Q * W * siteHom ι ι Q)‖ ≤ ‖Q‖^2 := by
  refine (norm_normalized_trace _).trans ?_
  have hn : ‖Wᴴ * auxHom ι ι Q * W‖ ≤ ‖Q‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [unitary_norm hw,mul_one]
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose,unitary_norm hw,one_mul]
    exact aux_norm_le Q
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul hn (site_norm_le _) (norm_nonneg _) (norm_nonneg _))

def spinFactor (d : ℕ) := (d:ℝ)^2 * (1+d)

namespace RectangleModule

variable {a s : ℕ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
  {q : Mat (Fin d)}

lemma pairZ_contract (htr : trace q = 0) : contract q R.pairZ = R.pairCharge q := by
  rw [← R.chargeTensor_contract htr,chargeTensor,contract_sub,contract_smul,contract_one,
    htr,zero_smul,smul_zero,sub_zero]

include ha hs in
lemma pairCharge_bound (htr : trace q = 0) :
    ‖R.pairCharge q‖ ≤ spinFactor d * s * ‖q‖ := by
  rw [← R.pairZ_contract htr]
  refine (norm_contract _ _).trans ?_
  rw [Fintype.card_fin]
  have h : 2 * halfWidth a s ≤ (1+d)*(s:ℝ) := by
    have h₁ : (a:ℝ) < d := by exact_mod_cast ha
    have h₂ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    unfold halfWidth
    nlinarith
  exact (mul_le_mul_of_nonneg_left ((R.totalSpin_norm ha).trans h) (by positivity)).trans_eq
    (by unfold spinFactor; ring)

include hs in
lemma crossingTrace_bound {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (u v : ℝ)
    (htr : trace q = 0) :
    ‖R.crossingTrace ha₀ ha u v x y q‖ ≤ (spinFactor d * s * ‖q‖)^2 := by
  rw [← R.crossing_trace ha₀ ha hs hx hy u v]
  exact (crossed_trace_norm (R.crossing_unitary ha₀ ha hs hx hy u v) _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (R.pairCharge_bound ha hs htr) _)

end RectangleModule
end Kpz.Profile.Scatter
