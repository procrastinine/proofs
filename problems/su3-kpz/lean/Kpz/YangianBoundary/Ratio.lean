import Kpz.YangianBoundary.Window
import Kpz.YangianBoundary.WideLayers

/-!
# Gibbs weight ratios near an arbitrary cut

Two interactions can differ on an entire window. Restricting both
to increasingly large neighborhoods gives a uniformly invertible
local approximation to the ratio of their Gibbs weights.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Setting Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalState

namespace FiniteRange

open Amplification

variable {d n w p : ℕ} {K t : ℝ}
    {A B : Fin n → Obs d n}

def coupled (w p : ℕ) (A B : Fin n → Obs d n) (t : ℝ) (r : ℕ) (b : Bool) :=
  (-t) • window p (if b then B else A) (w*r)

def relative (w p : ℕ) (A B : Fin n → Obs d n) (t : ℝ) (r : ℕ) :=
  weight (window p A (w*r)) t * weight (window p B (w*r)) (-t)

lemma coupled_zero (A B : Fin n → Obs d n) (w p : ℕ) (t : ℝ) :
    direct (coupled w p A B t 0) = 0 := by
  have h : coupled w p A B t 0 = 0 := by
    funext b
    rw [coupled,mul_zero,initial,smul_zero,Pi.zero_apply]
  rw [h,map_zero]

lemma relative_initial (A B : Fin n → Obs d n) (w p : ℕ) (t : ℝ) :
    relative w p A B t 0 = 1 := by
  simp [relative,initial, weight]

lemma relative_full (A B : Fin n → Obs d n) (hw : 1 ≤ w) (hp : p ≤ n) (t : ℝ) :
    relative w p A B t n = weight (∑ i, A i) t * weight (∑ i, B i) (-t) := by
  rw [relative,terminal _ hp (Nat.le_mul_of_pos_left _ hw),
    terminal _ hp (Nat.le_mul_of_pos_left _ hw)]

lemma relative_inverse (A B : Fin n → Obs d n) (w p r : ℕ) (t : ℝ) :
    relative w p B A t r * relative w p A B t r = 1 := by
  rw [relative,relative,mul_assoc,← mul_assoc (weight _ (-t)),weight_neg_mul,
    one_mul,weight_mul_neg]

lemma coupled_image (A B : Fin n → Obs d n) (w p r : ℕ) (t : ℝ) :
    imaginary (direct (coupled w p A B t r)) 1 (corner (1 : Obs d n)) =
      corner (relative w p A B t r) := by
  rw [imaginary_corner, mul_one]
  simp only [coupled, relative, Bool.false_eq_true, ite_false, ite_true, weight,
    ← smul_neg, neg_smul, one_smul, neg_neg]

def layerCost (w : ℕ) (K : ℝ) := 4 * w * K

def boundCost (w : ℕ) (K : ℝ) := Layers.radiusCost (layerCost w K) w

def limitCost (w : ℕ) (K : ℝ) := 2^(2*w) * boundCost w K

lemma bound_pos (w : ℕ) (K : ℝ) : 0 < boundCost w K := Real.exp_pos _

lemma cost_le (hw : 1 ≤ w) (K : ℝ) : 2 * boundCost w K ≤ limitCost w K := by
  unfold limitCost
  apply mul_le_mul_of_nonneg_right _ (bound_pos _ _).le
  exact (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))

variable (hA : FiniteRange A w K) (hB : FiniteRange B w K) (he : Agree p w A B)
    (ht : |t| ≤ 1)

include hA in
lemma large_cost : 1 ≤ limitCost w K := by
  have h := hA.nonneg
  have hc : 1 ≤ boundCost w K := Real.one_le_exp (by unfold layerCost; positivity)
  exact le_trans (by linarith : 1 ≤ 2 * boundCost w K) (cost_le hA.positive _)

variable [NeZero d]
include hA hB he ht

theorem coupled_layers :
    Layers (fun r => direct (coupled w p A B t r)) (corner (1 : Obs d n)) (layerCost w K) where
  step r := by
    rw [← map_sub]
    have hk := hA.nonneg
    have e (b : Bool) : ‖(coupled w p A B t r - coupled w p A B t (r+1)) b‖ ≤
        (2*w:ℝ)*K := by
      rw [Pi.sub_apply, coupled, coupled, Nat.mul_succ, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_neg]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans ?_
      split
      · exact hB.window_norm p _
      · exact hA.window_norm p _
    exact (mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) e)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold layerCost; ring)
  outer r := by
    rw [← map_sub]
    unfold Commute SemiconjBy
    rw [direct_corner, corner_direct, Matrix.mul_one, Matrix.one_mul]
    simp only [Pi.sub_apply, coupled, Bool.false_eq_true, ite_false, ite_true, ← smul_sub]
    rw [Nat.mul_succ w (r+1), he.step (Nat.le_mul_of_pos_right w (Nat.succ_pos r))]
  inner r := by
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    simp only [Pi.mul_apply, Pi.sub_apply, coupled, ← smul_sub, Nat.mul_succ]
    have hm : FiniteRange (if b then B else A) w K := by split <;> assumption
    exact (((hm.window_comm p _).smul_left (-t)).smul_right (-t)).eq

theorem relative_bound (r : ℕ) : ‖relative w p A B t r‖ ≤ limitCost w K := by
  have h := (coupled_layers hA hB he ht).bounded r
  rw [coupled_zero, norm_zero, mul_zero, zero_add, coupled_image, corner_norm,
    corner_norm, norm_one, one_mul] at h
  apply h.trans
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by norm_num : (0:ℝ) ≤ 2)).trans (cost_le hA.positive K)
  have hk := hA.nonneg
  have hs : (2:ℝ) ≤ 2^w :=
    (pow_one (2:ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) hA.positive)
  unfold layerCost
  gcongr

theorem relative_error {r : ℕ} (hr : r ≤ n) :
    ‖relative w p A B t n - relative w p A B t r‖ ≤
      boundCost w K * (1/2)^(w*r) := by
  have h := (coupled_layers hA hB he ht).wide_truncation w hA.positive hr
  rwa [coupled_zero, norm_zero, mul_zero, Real.exp_zero, one_mul, coupled_image,
    coupled_image, corner_sub, corner_norm, corner_norm, norm_one, one_mul] at h

end FiniteRange
end Kpz.ThermalState
