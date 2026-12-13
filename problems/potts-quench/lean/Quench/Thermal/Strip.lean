module

public import Quench.Thermal.Integral

/-!
# The analytic strip in imaginary time

For a nonzero separation the cylinder kernel admits a holomorphic
branch in 0 < Re z < 2π. A norm estimate uniform in Re z controls its
behavior near both vertical boundaries.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def cylinder (x r θ : ℝ) := (2*(Real.cosh r - Real.cos θ)) ^ (-x)

def base (r : ℝ) (z : ℂ) := 2 * ((Real.cosh r:ℂ) - cos z)

def cylinderMode (x r : ℝ) (m : ℕ) (z : ℂ) := exp (m * (z*I)) * base r z ^ (↑(-x):ℂ)

variable {x r : ℝ} {z : ℂ}

theorem base_re (r : ℝ) (z : ℂ) :
    (base r z).re = 2 * (Real.cosh r - Real.cos z.re * Real.cosh z.im) := by
  unfold base
  conv_lhs => rw [← re_add_im z,cos_add,cos_mul_I,sin_mul_I,← ofReal_cosh,
    ← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  simp [Complex.mul_re,-ofReal_cos]

theorem base_im (r : ℝ) (z : ℂ) :
    (base r z).im = 2 * (Real.sin z.re * Real.sinh z.im) := by
  unfold base
  conv_lhs => rw [← re_add_im z,cos_add,cos_mul_I,sin_mul_I,← ofReal_cosh,
    ← ofReal_sinh,← ofReal_cos,← ofReal_sin]
  simp [Complex.mul_im,-ofReal_sin,-ofReal_sinh]

theorem cylinder_gap (hr : 0 < r) (θ : ℝ) : 0 < 2*(Real.cosh r - Real.cos θ) := by
  have h : 1 < Real.cosh r := by
    simpa using Real.cosh_strictMonoOn (show (0:ℝ) ∈ Ici 0 from le_rfl) (mem_Ici.mpr hr.le) hr
  exact mul_pos zero_lt_two (sub_pos.mpr ((Real.cos_le_one _).trans_lt h))

theorem base_real (r θ : ℝ) : base r θ = ↑(2*(Real.cosh r - Real.cos θ)) := by
  unfold base
  push_cast
  rfl

theorem base_slit (hr : 0 < r) (hz : z.re ∈ Ioo 0 (2*π)) : base r z ∈ slitPlane := by
  rw [mem_slitPlane_iff,base_re,base_im]
  by_cases hi : z.im = 0
  · left
    simpa [hi] using cylinder_gap hr z.re
  rcases lt_trichotomy z.re π with hs|hs|hs
  · exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi hz.1 hs).ne' (Real.sinh_ne_zero.mpr hi)))
  · left
    rw [hs,Real.cos_pi,neg_one_mul,sub_neg_eq_add]
    exact mul_pos zero_lt_two (add_pos (Real.cosh_pos _) (Real.cosh_pos _))
  · have h : Real.sin z.re < 0 := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hz.2)
        (show 2*π-z.re < π by linarith)
      simpa using hp
    exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero h.ne (Real.sinh_ne_zero.mpr hi)))

theorem cylinderMode_diff (x : ℝ) (m : ℕ) (hr : 0 < r) (hz : z.re ∈ Ioo 0 (2*π)) :
    DifferentiableAt ℂ (cylinderMode x r m) z :=
  (show DifferentiableAt ℂ (fun z : ℂ => exp (m * (z*I))) z by fun_prop).mul
    ((show DifferentiableAt ℂ (base r) z by unfold base;fun_prop).cpow_const (base_slit hr hz))

theorem cylinderMode_real (x : ℝ) (m : ℕ) (hr : 0 < r) (θ : ℝ) :
    cylinderMode x r m θ = exp (m * ((θ:ℂ)*I)) * ↑(cylinder x r θ) := by
  rw [cylinderMode,base_real,cylinder,ofReal_cpow (cylinder_gap hr θ).le]

theorem cylinderMode_norm (x r : ℝ) (m : ℕ) (z : ℂ) :
    ‖cylinderMode x r m z‖ = decay m z.im * ‖base r z‖ ^ (-x) := by
  rw [cylinderMode,norm_mul,norm_cpow_real]
  simp [norm_exp,decay,mul_re]

theorem base_norm (r : ℝ) (z : ℂ) :
    |2 * (Real.cosh r - Real.cosh z.im)| ≤ ‖base r z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,Complex.sq_norm,normSq_apply,base_re,base_im]
  have h₁ : 1 ≤ Real.cosh r * Real.cosh z.im :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have h₂ := Real.cos_le_one z.re
  have h₃ : 0 ≤ (1 - Real.cos z.re) * (2 * Real.cosh r * Real.cosh z.im -
      (1 + Real.cos z.re)) := mul_nonneg (by linarith) (by linarith)
  have hs := Real.sin_sq_add_cos_sq z.re
  have hc := Real.cosh_sq_sub_sinh_sq z.im
  calc
    _ ≤ (2 * (Real.cosh r - Real.cosh z.im))^2 +
        4*((1 - Real.cos z.re) * (2 * Real.cosh r * Real.cosh z.im -
          (1 + Real.cos z.re))) := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      linear_combination -4 * Real.sinh z.im ^ 2 * hs +
        4 * (1 - Real.cos z.re^2) * hc

theorem cylinderMode_bound {m : ℕ} (hx : 0 < x) {z : ℂ} (hu : 0 ≤ z.im)
    (hr : Real.cosh z.im ≠ Real.cosh r) :
    ‖cylinderMode x r m z‖ ≤ |2 * (Real.cosh r - Real.cosh z.im)| ^ (-x) := by
  rw [cylinderMode_norm]
  have hd : decay m z.im ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hu)
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hd).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (mul_ne_zero two_ne_zero
    (sub_ne_zero.mpr hr.symm))) (base_norm _ _) (neg_nonpos.mpr hx.le)

end Quench.Thermal
end
