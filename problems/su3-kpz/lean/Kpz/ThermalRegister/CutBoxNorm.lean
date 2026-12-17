import Kpz.ThermalRegister.CutBoxCompress
import Kpz.ThermalRegister.CutComparator
import Kpz.ThermalRegister.CutGrowth
import Kpz.ThermalTransport.Interior

/-!
# Gibbs norms on nested boxes

Opening both margins around an interval changes its free Gibbs norm
by a fixed factor. Comparing through the split state gives the same
conclusion in the presence of any train. For a fixed size of the
register this bounds the operator norm on a local subspace.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] [Nonempty α] (η : Bond d) (β : ℝ) {m o : ℕ}

lemma thermal_pad_rev (h : o+(m+1) ≤ n+1) (A : Joint α d (m+1)) :
    thermal η β A ≤ correctionBound η (β/2)^4 * thermal η β (pad (n+1) o A) := by
  apply (sq_le_sq₀ (thermal_nonneg _ _ _)
    (mul_nonneg (by positivity) (thermal_nonneg _ _ _))).mp
  rw [mul_pow,thermal_sq,thermal_sq,← pow_mul,free,free,square_blocks,square_blocks,
      mul_left_comm (correctionBound _ _ ^ _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [block_pad]
  exact square_pad_rev η β h _

def freePrice (B : ℝ) := splitPrice η β B * correctionBound η (-β)

def freeCost (B : ℝ) := freePrice η (β/2) B * Real.sqrt (freePrice η β B)

lemma freePrice_pos (B : ℝ) : 0 < freePrice η β B :=
  mul_pos (splitPrice_pos _ _ _) (lt_of_lt_of_le zero_lt_one (one_le_correctionBound _ _))

lemma freeCost_pos (B : ℝ) : 0 < freeCost η β B :=
  mul_pos (freePrice_pos _ _ _) (Real.sqrt_pos.mpr (freePrice_pos _ _ _))

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] {η : Bond d} (T : Train η R) (β : ℝ)
  {m r : ℕ} {B : ℝ}

lemma free_ratios (hB : T.B ≤ B) (n : ℕ) :
    RatioBound (T.centre n) (free η α (edges n)) β (freePrice η β B) := by
  have h := (T.split_ratios β n).trans (free_split_ratioBound η β n).symm
  have hc : 0 ≤ correctionBound η (-β) :=
    le_trans zero_le_one (one_le_correctionBound _ _)
  have hle := mul_le_mul_of_nonneg_right (splitPrice_mono η β hB) hc
  exact ⟨h.forward.trans hle,h.backward.trans hle⟩

lemma rms_to_thermal (hB : T.B ≤ B) (n : ℕ) (X : Joint α d (edges n+1)) :
    thermal η β X ≤ freeCost η β B * T.rms β n X :=
  (T.free_ratios β hB n).compare (T.free_ratios (β/2) hB n)
    (T.centre_herm _) (free_herm _) _

lemma thermal_to_rms (hB : T.B ≤ B) (n : ℕ) (X : Joint α d (edges n+1)) :
    T.rms β n X ≤ freeCost η β B * thermal η β X :=
  (T.free_ratios β hB n).symm.compare (T.free_ratios (β/2) hB n).symm
    (free_herm _) (T.centre_herm _) _

lemma boxPad_rms (hB : T.B ≤ B) (hmn : m ≤ n) (A : Joint α d (edges m+1)) :
    T.rms β n (boxPad m n A) ≤
      freeCost η β B ^ 2 * correctionBound η (β/2)^4 * T.rms β m A := by
  have hc := freeCost_pos η β B
  refine (T.thermal_to_rms β hB n _).trans ((mul_le_mul_of_nonneg_left
    ((thermal_pad η β (boxFits hmn) A).trans (mul_le_mul_of_nonneg_left
      (T.rms_to_thermal β hB m A) (by positivity))) hc.le).trans ?_)
  exact le_of_eq (by ring)

lemma boxPad_rms_rev (hB : T.B ≤ B) (hmn : m ≤ n) (A : Joint α d (edges m+1)) :
    T.rms β m A ≤
      freeCost η β B ^ 2 * correctionBound η (β/2)^4 * T.rms β n (boxPad m n A) := by
  have hc := freeCost_pos η β B
  refine (T.thermal_to_rms β hB m _).trans ((mul_le_mul_of_nonneg_left
    ((thermal_pad_rev η β (boxFits hmn) A).trans (mul_le_mul_of_nonneg_left
      (T.rms_to_thermal β hB n _) (by positivity))) hc.le).trans ?_)
  exact le_of_eq (by unfold boxPad; ring)

lemma rms_to_op_local (hr : r ≤ n) {X : Joint α d (edges n+1)} (hx : Middle n r X) :
    ‖X‖ ≤ (T.baseCost β)^(r+1) *
      (freeCost η β T.B ^ 2 * correctionBound η (β/2)^4 * T.rms β n X) := by
  obtain ⟨Y,_,rfl⟩ := hx.compress le_rfl hr
  exact (NonUnitalStarAlgHom.norm_apply_le (boxStar hr) Y).trans
    ((T.rms_to_op β r Y).trans (mul_le_mul_of_nonneg_left
      (T.boxPad_rms_rev β le_rfl hr Y) (pow_nonneg (T.baseCost_pos β).le _)))

end Train
end Kpz.ThermalTransport
