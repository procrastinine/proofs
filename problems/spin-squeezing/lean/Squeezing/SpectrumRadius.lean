module

public import Squeezing.SpectrumOperator

@[expose] public section

/-!
# Removing radial fluctuations from the transverse observable
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators
namespace Radius

variable {N : ℕ} {k : ℝ}

def factor (T : Op N) := 1 + ((2:ℂ)⁻¹) • (1-T)
def correct (Z : Op N) := Z * factor (star Z*Z)
def poly (T : Op N) := factor T*T*factor T

theorem star_plus (X Y : Op N) : star (X + Y) = star X + star Y := star_add X Y
theorem star_minus (X Y : Op N) : star (X - Y) = star X - star Y := star_sub X Y
theorem star_const (c : ℂ) (X : Op N) : star (c • X) = star c • star X := star_smul c X

theorem factor_star {T : Op N} (h : star T = T) : star (factor T) = factor T := by
  unfold factor
  rw [star_plus,star_one,star_const,star_minus,star_one,h]
  simp

theorem smul_left (c : ℂ) (X Y : Op N) : (c • X)*Y = c • (X*Y) := rfl

theorem smul_right (c : ℂ) (X Y : Op N) : X*(c • Y) = c • (X*Y) := by
  ext v
  exact congrArg (fun w : Space N => w _) (X.map_smul c (Y v))

theorem factor_push (Z : Op N) : factor (Z*star Z)*Z = Z*factor (star Z*Z) := by
  rw [factor,factor,add_mul,mul_add,one_mul,mul_one,smul_left,smul_right,
    sub_mul,mul_sub,one_mul,mul_one,mul_assoc]

theorem correct_sq (Z : Op N) : star (correct Z)*correct Z = poly (star Z*Z) := by
  rw [correct,star_mul,factor_star (by simp)]
  simp only [poly,mul_assoc]

theorem correct_rev (Z : Op N) : correct Z*star (correct Z) = poly (Z*star Z) := by
  rw [correct,←factor_push,star_mul,factor_star (by simp)]
  simp only [poly,mul_assoc]

theorem factor_norm {X : Op N} (hk : 0 ≤ k) (hx : ‖X‖ ≤ k) :
    ‖factor X‖ ≤ k+2 := by
  unfold factor
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_inv]
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  have h₁ : ‖(1:Op N)‖ ≤ 1 := le_of_eq (norm_one)
  rw [ht]
  linarith [norm_sub_le (1:Op N) X]

theorem factor_diff (X Y : Op N) : factor X-factor Y = -((2:ℂ)⁻¹) • (X-Y) := by
  simp only [factor,smul_sub,neg_smul]
  abel

theorem factor_small (X Y : Op N) : ‖factor X-factor Y‖ ≤ ‖X-Y‖ := by
  rw [factor_diff,norm_smul,norm_neg,norm_inv]
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [ht]
  linarith [norm_nonneg (X-Y)]

theorem change_poly (X Y : Op N) :
    poly X-poly Y = factor X*X*(factor X-factor Y) +
      factor X*(X-Y)*factor Y + (factor X-factor Y)*Y*factor Y := by
  unfold poly
  simp only [mul_sub,sub_mul,mul_assoc]
  abel

def coeff (k : ℝ) := (k+2)*k+(k+2)^2+k*(k+2)

theorem coeff_pos (hk : 0 ≤ k) : 0 < coeff k := by unfold coeff; positivity

theorem lip {X Y : Op N} (hk : 0 ≤ k) (hx : ‖X‖ ≤ k) (hy : ‖Y‖ ≤ k) :
    ‖poly X-poly Y‖ ≤ coeff k*‖X-Y‖ := by
  have ht := factor_norm hk hx
  have hs := factor_norm hk hy
  have hf := factor_small X Y
  rw [change_poly]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_mul_le _ _)).trans
  apply (add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) le_rfl).trans
  calc
    _ ≤ (k+2)*k*‖X-Y‖ + (k+2)*‖X-Y‖*(k+2) + ‖X-Y‖*k*(k+2) := by gcongr
    _ = _ := by unfold coeff; ring

theorem factor_vec (X : Op N) (v : Space N) :
    ‖(factor X-1) v‖ ≤ ‖(X-1) v‖ := by
  have hp : factor X-1 = -((2:ℂ)⁻¹) • (X-1) := by
    simpa [factor] using factor_diff X 1
  rw [hp,smul_apply,norm_smul,norm_neg,norm_inv]
  have ht : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [ht]
  linarith [norm_nonneg ((X-1) v)]

theorem lip_vec {X : Op N} (hk : 1 ≤ k) (hx : ‖X‖ ≤ k) (v : Space N) :
    ‖(poly X-1) v‖ ≤ coeff k*‖(X-1) v‖ := by
  have ht := factor_norm (by linarith) hx
  have hf := factor_vec X v
  have he : poly X - 1 = factor X*X*(factor X-1) + factor X*(X-1) + (factor X-1) := by
    unfold poly
    simp only [mul_sub,mul_one,mul_assoc]
    abel
  rw [he,add_apply,add_apply]
  change ‖factor X (X ((factor X-1) v)) + factor X ((X-1) v) + (factor X-1) v‖ ≤ _
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hf).trans
  apply (add_le_add (add_le_add ((factor X).le_opNorm _) ((factor X).le_opNorm _)) le_rfl).trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (X.le_opNorm _)
    (norm_nonneg _)) le_rfl) le_rfl).trans
  calc
    _ ≤ (k+2)*(k*‖(X-1) v‖) + (k+2)*‖(X-1) v‖ + ‖(X-1) v‖ := by gcongr
    _ = ((k+2)*k + (k+2) + 1)*‖(X-1) v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold coeff; nlinarith) (norm_nonneg _)

end Radius

end Squeezing.RotationSpectrum
