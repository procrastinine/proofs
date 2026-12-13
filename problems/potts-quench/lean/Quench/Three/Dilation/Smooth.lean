module

public import Quench.Three.Dilation.Gaussian

/-!
# Entire functions of controlled growth from measurements at real scales
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open MeasureTheory Real
variable {g : ℝ → ℂ} {C : ℝ}

theorem max_bound (n : ℕ) {D : ℝ} {z : ℂ} (hz : |z.im| ≤ D) (t : ℝ) :
    weight t * ‖gaussian n (z-t)‖ ≤
      weight z.re * (((n:ℝ)+1)/√π * exp (((n+1:ℝ)*D)^2+1)) *
        exp (-(1/2:ℝ)*(t-z.re)^2) := by
  refine (weighted_bound n t z).trans ?_
  rw [mul_pow _ z.im,mul_pow _ D,← sq_abs z.im]
  have := weight_pos z.re
  gcongr

theorem disk_bound (n : ℕ) (D : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ ≤ D → ∀ t : ℝ,
      weight t * ‖gaussian n (z-t)‖ ≤ A * exp (-(1/4:ℝ)*t^2) := by
  let c := ((n:ℝ)+1)/√π * exp (((n+1:ℝ)*D)^2+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨2 * exp D * c * exp (D^2/2), by positivity,?_⟩
  intro z hz t
  have hr := (Complex.abs_re_le_norm z).trans hz
  refine (max_bound n ((Complex.abs_im_le_norm z).trans hz) t).trans ?_
  have hw := (weight_abs z.re).trans (by gcongr : 2 * exp |z.re| ≤ 2 * exp D)
  have hs : z.re^2 ≤ D^2 := by rw [← sq_abs]; gcongr
  rw [mul_assoc (2 * exp D * c),← exp_add]
  apply mul_le_mul (mul_le_mul_of_nonneg_right hw hc.le) _ (by positivity) (by positivity)
  rw [exp_le_exp]
  nlinarith [sq_nonneg (t-2*z.re)]

theorem RealGrowth.smooth_diff (hg : RealGrowth g) (n : ℕ) :
    Differentiable ℂ (smooth n g) := by
  intro z
  obtain ⟨hc,C,hC,h⟩ := hg
  obtain ⟨A,hA,ha⟩ := disk_bound n (‖z‖+1)
  refine (analytic_integral (F := fun w t => g t * gaussian n (w-t)) (z := z)
    (fun _ => by unfold gaussian; fun_prop)
    ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1/4:ℝ))).const_mul (C*A)) ?_).differentiableAt
  filter_upwards [(continuous_norm.tendsto z).eventually
    (gt_mem_nhds (lt_add_one ‖z‖))] with w hw
  intro t
  refine ⟨by unfold gaussian; fun_prop,?_⟩
  rw [norm_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ha w hw.le t) hC.le)

theorem RealGrowth.smooth_growth (hg : RealGrowth g) (n : ℕ) :
    Growth (smooth n g) := by
  obtain ⟨_,C,hC,h⟩ := hg
  intro D hD
  let A := ((n:ℝ)+1)/√π * exp (((n+1:ℝ)*D)^2+1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨C*A*√(π/(1/2)),by positivity,?_⟩
  intro z hz
  have hi : Integrable (fun t => exp (-(1/2:ℝ)*(t-z.re)^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).comp_sub_right _
  refine (norm_integral_le_of_norm_le (f := fun t : ℝ => g t * gaussian n (z-t))
    (hi.const_mul (C*(weight z.re * A))) ?_).trans_eq ?_
  · filter_upwards with t
    rw [norm_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (max_bound n hz t) hC.le)
  · rw [integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ => exp (-(1/2:ℝ)*t^2)) z.re,integral_gaussian]
    unfold weight
    ring

end Quench.Potts.Three.Magnetic.Dilation
end
