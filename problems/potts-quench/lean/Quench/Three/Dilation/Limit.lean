module

public import Quench.Three.Dilation.Smooth

/-!
# Removing the smoothing on the line of real circumferences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open MeasureTheory Real
variable {g f : ℝ → ℂ}

theorem RealGrowth.smooth_mono (_ : RealGrowth g) (hf : RealGrowth f)
    (h : ∀ t : ℝ, g t = ↑(g t).re ∧ f t = ↑(f t).re ∧ 0 ≤ (g t).re ∧ (g t).re ≤ (f t).re)
    (n : ℕ) (r : ℝ) : ‖smooth n g r‖ ≤ ‖smooth n f r‖ := by
  have hi := hf.smooth_integrable n r
  refine le_trans ?_ (Complex.re_le_norm (smooth n f r))
  refine le_trans ?_ (integral_re hi).le
  refine norm_integral_le_of_norm_le hi.re (ae_of_all _ fun t => ?_)
  obtain ⟨hg,hf',h₁,h₂⟩ := h t
  simp only [RCLike.re_to_complex]
  rw [← Complex.ofReal_sub,gaussian_real,hg,hf',← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.norm_real,Complex.ofReal_re,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem smooth_rescale (n : ℕ) (g : ℝ → ℂ) (r : ℝ) :
    smooth n g r =
      (∫ s : ℝ, g (s/((n:ℝ)+1)+r) * ↑(exp (-1*s^2))) / (↑(√π):ℂ) := by
  let b : ℝ := n + 1
  have hb : 0 < b := by unfold b; positivity
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ht (s : ℝ) : ((n:ℝ)+1)*(r-(s/b+r)) = -s := by
    change b * _ = _
    field_simp
    ring
  have h := Measure.integral_comp_div (fun t : ℝ => g (t+r) *
    gaussian n ((r:ℂ)-↑(t+r))) b
  rw [abs_of_pos hb,integral_add_right_eq_self
    (fun t : ℝ => g t * gaussian n ((r:ℂ)-t)) r,Complex.real_smul] at h
  apply mul_left_cancel₀ hb'
  rw [smooth,← h,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [← Complex.ofReal_sub,gaussian_real,ht,neg_sq,neg_one_mul,Complex.ofReal_mul,
    Complex.ofReal_div]
  unfold b
  ring

theorem RealGrowth.smooth_limit (hg : RealGrowth g) (r : ℝ) :
    Tendsto (fun n => smooth n g r) atTop (𝓝 (g r)) := by
  obtain ⟨hc,C,hC,h⟩ := hg
  let a (n : ℕ) := (n:ℝ)+1
  let F (n : ℕ) (s : ℝ) := g (s/a n+r) * ↑(exp (-1*s^2))
  have hi : Tendsto (fun n => ∫ s, F n s) atTop
      (𝓝 (∫ s : ℝ, g r * ↑(exp (-1*s^2)))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => by unfold F; fun_prop)
      ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).const_mul
        (C * weight r * exp 1)) ?_ ?_
    · intro n
      filter_upwards with t
      have ha : 1 ≤ a n := by simp [a]
      have ht : |t/a n+r-r| ≤ |t| := by
        rw [add_sub_cancel_right,abs_div,abs_of_pos (zero_lt_one.trans_le ha)]
        exact div_le_self (abs_nonneg _) ha
      have hw := (weight_le (t/a n+r) r).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (weight_pos r).le)
      dsimp only [F]
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
      refine (mul_le_mul_of_nonneg_right
        ((h _).trans (mul_le_mul_of_nonneg_left hw hC.le)) (exp_pos _).le).trans ?_
      rw [← mul_assoc C,mul_assoc (C * weight r),mul_assoc (C * weight r),
        ← exp_add,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (weight_pos _).le)
      rw [exp_le_exp]
      linarith [damping t 1 le_rfl]
    · filter_upwards with t
      have ht : Tendsto (fun n => t/a n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun i => (lt_add_one (i:ℝ)).le)
          tendsto_natCast_atTop_atTop)
      have hj := ht.add_const r
      rw [zero_add] at hj
      exact ((hc.tendsto _).comp hj).mul_const _
  rw [integral_const_mul,integral_complex_ofReal,integral_gaussian,div_one] at hi
  have hu := hi.div_const (↑(√π):ℂ)
  rw [mul_div_cancel_right₀ _ (show (↑(√π):ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity))] at hu
  exact hu.congr fun n => (smooth_rescale n g r).symm

end Quench.Potts.Three.Magnetic.Dilation
end
