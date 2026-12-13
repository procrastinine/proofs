module

public import Quench.Potts.StripLog

/-!
# A periodic factor vanishing at the corners of the fundamental rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real

def damp (T : ℝ) (z : ℂ) := Complex.exp (2 * π * Complex.I * z - (↑(2*π*T:ℝ)))

def weight (T : ℝ) (z : ℂ) := (1 - damp T z) * (1 - damp T (-z))

variable {T B : ℝ} {z : ℂ}

theorem damp_norm (T : ℝ) (z : ℂ) : ‖damp T z‖ = exp (-(2*π*(T+z.im))) := by
  rw [damp,Complex.norm_exp]
  congr 1
  simp
  ring

theorem damp_le (h : |z.im| ≤ B) (T : ℝ) :
    ‖damp T z‖ ≤ exp (-(2*π*(T-B))) := by
  rw [damp_norm]
  apply exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs z.im]) (by positivity))

theorem damp_one (h : |z.im| ≤ T) : ‖damp T z‖ ≤ 1 :=
  (damp_le h T).trans (by simp)

theorem one_sub_damp (h : |z.im| ≤ T) : ‖1-damp T z‖ ≤ 2 := by
  simpa using (norm_sub_le (1:ℂ) (damp T z)).trans
    (show ‖(1:ℂ)‖+‖damp T z‖ ≤ 2 by rw [norm_one];linarith [damp_one h])

theorem damp_add (T : ℝ) (z : ℂ) : damp T (z+1) = damp T z := by
  rw [damp,damp,show 2 * (π:ℂ) * Complex.I * (z+1) - (↑(2*π*T:ℝ)) =
    (2 * π * Complex.I * z - (↑(2*π*T:ℝ))) + 2*π*Complex.I by ring, Complex.exp_periodic]

theorem weight_add (T : ℝ) (z : ℂ) : weight T (z+1) = weight T z := by
  have h := damp_add T (-(z+1))
  rw [show -(z+1)+1 = -z by ring] at h
  rw [weight,weight,damp_add,← h]

theorem weight_neg (T : ℝ) (z : ℂ) : weight T (-z) = weight T z := by
  simp [weight,mul_comm]

theorem weight_analytic (T : ℝ) (z : ℂ) : AnalyticAt ℂ (weight T) z := by
  have h : ∀ w, DifferentiableAt ℂ (weight T) w := by
    unfold weight damp
    intro w
    fun_prop
  exact Differentiable.analyticAt h z

theorem weight_le (h : |z.im| ≤ T) : ‖weight T z‖ ≤ 4 := by
  rw [weight,norm_mul]
  exact (mul_le_mul (one_sub_damp h) (one_sub_damp (z := -z) (by simpa))
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem weight_error (h : |z.im| ≤ B) (ht : B ≤ T) :
    ‖weight T z - 1‖ ≤ 3 * exp (-(2*π*(T-B))) := by
  rw [weight,show (1-damp T z)*(1-damp T (-z)) - 1 =
      -(damp T z * (1-damp T (-z)) + damp T (-z)) by ring,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hv : |(-z).im| ≤ B := by simpa
  linarith [damp_le hv T, mul_le_mul (damp_le h T) (one_sub_damp (hv.trans ht))
    (norm_nonneg _) (exp_pos _).le]

theorem damp_bottom (h : z.im = -T) : ‖1-damp T z‖ = 2*|sin (π*z.re)| := by
  have he : 2 * (π:ℂ) * Complex.I * z - (↑(2*π*T:ℝ)) =
      Complex.I * (↑(2*π*z.re:ℝ)) := by
    apply Complex.ext <;> simp [h]
  rw [norm_sub_rev,damp,he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),show 2*π*z.re/2 = π*z.re by ring]

theorem weight_bottom (h : z.im = -T) (ht : 0 ≤ T) :
    ‖weight T z‖ ≤ 4*|sin (π*z.re)| := by
  rw [weight,norm_mul,damp_bottom h]
  have hv : |(-z).im| ≤ T := by simp [h,abs_of_nonneg ht]
  linarith [mul_le_mul_of_nonneg_left (one_sub_damp hv)
    (abs_nonneg (sin (π*z.re)))]

theorem weight_edge (hy : |z.im| = T) : ‖weight T z‖ ≤ 4*|sin (π*z.re)| := by
  have ht : 0 ≤ T := hy ▸ abs_nonneg z.im
  rcases (abs_eq ht).mp hy with h|h
  · simpa [weight_neg] using weight_bottom (z := -z) (by simp [h]) ht
  · exact weight_bottom h ht

theorem weight_end (hy : |z.im| = T) (hz : z ∈ band) :
    ‖weight T z‖ ≤ 4 * π * min z.re (1-z.re) := by
  refine (weight_edge hy).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_min_of_nonneg _ _ pi_pos.le]
  refine le_min (abs_sin_le_abs.trans_eq (abs_of_nonneg (mul_nonneg pi_pos.le hz.1))) ?_
  rw [← sin_pi_sub,mul_sub,mul_one]
  exact abs_sin_le_abs.trans_eq (abs_of_nonneg (by nlinarith [pi_pos,hz.2]))

end Quench.Potts.Interpolation
end
