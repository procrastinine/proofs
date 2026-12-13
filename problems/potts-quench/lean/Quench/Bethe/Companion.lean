module

public import Quench.Bethe.Strip

/-!
# A conjugate kernel for the real-variable proof of the strip transform
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Strip

variable {b a : ℝ}

def companion (b x : ℝ) := sinh x/(cosh x + cos b) - tanh x
def tilt (b x : ℝ) := (1+cosh x*cos b) / (cosh x + cos b)^2
def residual (x : ℝ) := (cosh x)⁻¹ ^ 2

theorem wave_tilt (hb : |b| < π) (x : ℝ) :
    HasDerivAt (fun u => wave u x) (tilt b x) b := by
  convert (hasDerivAt_sin b).div ((hasDerivAt_cos b).const_add (cosh x))
    (denom hb x).ne' using 1
  · rfl
  unfold tilt
  congr 1
  linear_combination -(sin_sq_add_cos_sq b)

theorem companion_tilt (hb : |b| < π) (x : ℝ) :
    HasDerivAt (fun u => companion u x) (-slope b x) b := by
  convert ((hasDerivAt_const b (sinh x)).div ((hasDerivAt_cos b).const_add (cosh x))
    (denom hb x).ne').sub_const (tanh x) using 1
  · rfl
  unfold slope
  ring

theorem companion_deriv (hb : |b| < π) (x : ℝ) :
    HasDerivAt (companion b) (tilt b x - residual x) x := by
  have h := cosh_pos x
  have h1 : HasDerivAt tanh (residual x) x := by
    simp only [funext tanh_eq_sinh_div_cosh]
    convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) h.ne' using 1
    unfold residual
    rw [inv_pow,← one_div]
    congr 1
    linear_combination -(cosh_sq_sub_sinh_sq x)
  convert ((hasDerivAt_sinh x).div ((hasDerivAt_cosh x).add_const (cos b))
    (denom hb x).ne').sub h1 using 1
  · rfl
  unfold tilt
  congr 2
  linear_combination -(cosh_sq_sub_sinh_sq x)

theorem tilt_bound (ha : |a| < π) (hb : |b| ≤ |a|) (x : ℝ) :
    ‖tilt b x‖ ≤ (2/(gap a)^2) * (cosh x)⁻¹ := by
  have hp := gap_pos ha
  have ht := cosh_pos x
  have hd := denom (hb.trans_lt ha) x
  have hn : |1+cosh x * cos b| ≤ 2*cosh x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ht,abs_one,two_mul]
    exact add_le_add (one_le_cosh x) (mul_le_of_le_one_right ht.le (abs_cos_le_one b))
  rw [tilt,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hd)]
  refine (div_le_div₀ (by positivity) hn (by positivity)
    (pow_le_pow_left₀ (by positivity) (lower_bound ha hb x) 2)).trans_eq ?_
  field_simp

theorem wave_bound (ha : |a| < π) (hb : |b| ≤ |a|) (x : ℝ) :
    ‖wave b x‖ ≤ (gap a)⁻¹ * (cosh x)⁻¹ := by
  have hp := gap_pos ha
  have ht := cosh_pos x
  have hd := denom (hb.trans_lt ha) x
  rw [wave,Real.norm_eq_abs,abs_div,abs_of_pos hd]
  exact (div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity)
    (lower_bound ha hb x)).trans_eq (by field_simp)

theorem companion_bound (ha : |a| < π) (hb : |b| ≤ |a|) (x : ℝ) :
    ‖companion b x‖ ≤ (gap a)⁻¹ * (cosh x)⁻¹ := by
  have hp := gap_pos ha
  have ht := cosh_pos x
  have hd := denom (hb.trans_lt ha) x
  have he : companion b x = -(tanh x * cos b) / (cosh x + cos b) := by
    rw [companion,tanh_eq_sinh_div_cosh]
    field_simp
    ring
  rw [he,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos hd]
  have hn := (mul_le_of_le_one_left (abs_nonneg (cos b)) (abs_tanh_lt_one x).le).trans
    (abs_cos_le_one b)
  exact (div_le_div₀ zero_le_one hn (by positivity)
    (lower_bound ha hb x)).trans_eq (by field_simp)

theorem residual_bound (x : ℝ) : ‖residual x‖ ≤ (cosh x)⁻¹ := by
  rw [residual,norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_cosh x))

end Strip

end Quench.Bethe
end
