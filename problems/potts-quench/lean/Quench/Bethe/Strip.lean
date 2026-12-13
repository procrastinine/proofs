module

public import Quench.Bethe.PhaseP

/-!
# A harmonic strip kernel and its integrable derivative bounds
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Strip

variable {b a : ℝ}

/-- The harmonic measure kernel of a strip, without its constant factor. -/
def wave (b x : ℝ) := sin b/(cosh x + cos b)

def slope (b x : ℝ) := -sin b * sinh x / (cosh x + cos b)^2

def gap (a : ℝ) := min 1 (1+cos a)

theorem gap_pos (ha : |a| < π) : 0 < gap a := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg a) le_rfl ha
  rw [cos_pi,cos_abs] at hc
  exact lt_min one_pos (by linarith)

theorem lower_bound (ha : |a| < π) (hb : |b| ≤ |a|) (x : ℝ) :
    gap a * cosh x ≤ cosh x + cos b := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg b) ha.le hb
  rw [cos_abs,cos_abs] at hc
  have hg : gap a ≤ 1 := min_le_left _ _
  have hk : gap a ≤ 1+cos a := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr (one_le_cosh x))]

theorem denom (hb : |b| < π) (x : ℝ) : 0 < cosh x + cos b :=
  (mul_pos (gap_pos hb) (cosh_pos _)).trans_le (lower_bound hb le_rfl x)

theorem sinh_abs (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (cosh_pos x).le]
  exact Real.sqrt_le_sqrt (by linarith [cosh_sq_sub_sinh_sq x])

theorem wave_deriv (hb : |b| < π) (x : ℝ) :
    HasDerivAt (wave b) (slope b x) x := by
  convert (hasDerivAt_const x (sin b)).div ((hasDerivAt_cosh x).add_const (cos b))
    (denom hb x).ne' using 1
  · rfl
  simp [slope]

theorem slope_bound (ha : |a| < π) (hb : |b| ≤ |a|) (x : ℝ) :
    ‖slope b x‖ ≤ (gap a ^ 2)⁻¹ * (cosh x)⁻¹ := by
  have hp := gap_pos ha
  have ht := cosh_pos x
  have hd := denom (hb.trans_lt ha) x
  rw [slope,Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_pos (sq_pos_of_pos hd)]
  refine (div_le_div₀ ht.le ((mul_le_of_le_one_left (abs_nonneg (sinh x))
      (abs_sin_le_one b)).trans (sinh_abs x)) (by positivity)
      (pow_le_pow_left₀ (by positivity) (lower_bound ha hb x) 2)).trans_eq ?_
  field_simp

theorem sech_integrable {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => (cosh (c*x))⁻¹) := by
  refine ((density_integrable.comp_mul_left' (div_pos hc pi_pos).ne').const_mul 2).congr ?_
  filter_upwards with x
  simp only [density,show π*(c/π*x) = c*x by field_simp]
  field_simp

theorem sech_moment {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => x * (cosh (c*x))⁻¹) := by
  have hi := density_moment.comp_mul_left' (div_pos hc pi_pos).ne'
  refine (hi.const_mul (2*π/c)).congr ?_
  filter_upwards with x
  simp only [density,show π*(c/π*x) = c*x by field_simp]
  field_simp

end Strip

end Quench.Bethe
end
