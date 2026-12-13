import Kpz.Profile.JetIntegrated

/-!
# Strip estimates for the value at the centre
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet.Strip

variable {t : ℝ}

private lemma sixth (x : ℝ) : (1+|x|)^6 ≤ 4*(2*cosh (π*x)) := by
  have hx : 1+|x| ≤ 2*exp ((|x|-1)/2) := by
    linarith only [add_one_le_exp ((|x|-1)/2)]
  have hh : 16 ≤ exp 3 := by
    rw [show (3:ℝ) = 1+1+1 by norm_num,exp_add,exp_add]
    exact (by norm_num : (16:ℝ) ≤ 2.7*2.7*2.7).trans (by
      have h : 2.7 ≤ exp 1 := by linarith only [exp_one_gt_d9]
      gcongr)
  calc
    _ ≤ (2*exp ((|x|-1)/2))^6 := pow_le_pow_left₀ (by positivity) hx _
    _ = 4*16*exp (3*|x|-3) := by
      rw [mul_pow,← exp_nat_mul]; norm_num; ring_nf
    _ ≤ 4*exp 3*exp (3*|x|-3) := by gcongr
    _ = 4*exp (3*|x|) := by rw [mul_assoc,← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg x))).trans (strip_lower _))
      (by norm_num)

lemma value_weight (ht : 10/11 ≤ t) (ht' : t ≤ 1) :
    Integrable (fun y => |density 0 t y| * (1+|y|)^4) ∧
      (∫ y, |density 0 t y| * (1+|y|)^4) ≤ 14 := by
  have ht₀ : 0 < t := by linarith
  obtain ⟨hi,hb⟩ := (density_cost.choose_spec.2 t (by linarith) ht' 0)
  obtain ⟨hc,hπ⟩ := cauchy_kernel (show (0:ℝ)<1 by norm_num)
  refine ⟨hi,(integral_mono hi (hc.const_mul (4.4:ℝ)) ?_).trans ?_⟩
  · intro y
    have h₀ : strip (y/t) ≤ strip y := by
      rw [div_eq_mul_inv]
      exact strip_mul_le y (by rw [inv_eq_one_div]; exact (le_div_iff₀ ht₀).mpr (by linarith))
    have h₁ : |density 0 t y| ≤ 1.1*strip y := by
      rw [density_zero,abs_of_pos (div_pos (strip_pos _) ht₀),div_le_iff₀ ht₀]
      linarith only [h₀,mul_le_mul_of_nonneg_left ht (strip_pos y).le]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    have hp := cosh_pos (π*y)
    unfold strip
    field_simp
    linarith only [sixth y]
  rw [integral_const_mul]
  linarith only [hπ,Real.pi_lt_d2]

lemma value_distance (ht : 10/11 ≤ t) (ht' : t ≤ 1) :
    Integrable (fun y => density 0 t y - initial 0 y) ∧
      (∫ y, |density 0 t y - initial 0 y|) ≤ 1400*(1-t) := by
  have hi := (density_distance.choose_spec.2 t (by linarith) ht' 0).1
  obtain ⟨hf,hb⟩ := value_weight (t := 1) (by norm_num) le_rfl
  have hm :=  hf.const_mul ((8*π+4*π^2)*(1-t))
  refine ⟨hi,(integral_mono hi.abs hm (density_approximation 0 (by linarith) ht')).trans ?_⟩
  rw [integral_const_mul]
  have ht₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  have hp : 8*π+4*π^2 ≤ 100 := by nlinarith only [pi_le_four,sq_nonneg π,pi_pos]
  linarith only [mul_le_mul_of_nonneg_right hp ht₀]

end Kpz.Profile.Cut.Jet.Strip
