module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The integrable angular weight in a thermal cone

When space is measured in units of the delay, the two edges of the
cone contribute the factor (1−v²)⁻ˣ. Its integral for x < 1 is the
beta function B(1/2, 1−x).
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def coneWeight (x v : ℝ) := (1-v^2)^(-x)

def coneBeta (x : ℝ) := Gamma (1/2) * Gamma (1-x) / Gamma (1/2 + (1-x))

theorem coneBeta_pos (hx : x < 1) : 0 < coneBeta x :=
  div_pos (mul_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by linarith)))
    (Gamma_pos_of_pos (by linarith))

theorem coneWeight_pos (x : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) : 0 < coneWeight x v := by
  refine rpow_pos_of_pos (sub_pos.mpr ?_) _
  nlinarith [mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2)]

private theorem sq_image : (fun v : ℝ => v^2) '' (Ioo (0:ℝ) 1) = Ioo (0:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨pow_pos ht.1 _, by simpa using pow_lt_one₀ ht.1.le ht.2 (by norm_num : 2 ≠ 0)⟩
  intro hy
  exact ⟨√y,⟨sqrt_pos.mpr hy.1,(sqrt_lt' one_pos).mpr (by simpa using hy.2)⟩,sq_sqrt hy.1.le⟩

private theorem beta_at_square (x : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    |2*v| • (((↑(v^2) : ℂ) ^ (↑(1/2 : ℝ) - 1 : ℂ)) *
      ((1 - ↑(v^2) : ℂ) ^ (↑(1-x : ℝ) - 1 : ℂ))) = ((2*coneWeight x v : ℝ):ℂ) := by
  have hv' := hv.1
  have hn : 0 ≤ 1-v^2 := sub_nonneg.mpr (pow_le_one₀ hv'.le hv.2.le)
  have hr : (v^2)^((1/2:ℝ)-1) = v⁻¹ := by
    rw [← rpow_natCast_mul hv'.le]
    norm_num [rpow_neg_one]
  rw [abs_of_pos (by positivity),Complex.real_smul,
    show ↑(1/2 : ℝ) - (1:ℂ) = ↑((1/2:ℝ)-1) by push_cast;rfl,
    show ↑(1-x : ℝ) - (1:ℂ) = ↑(-x:ℝ) by push_cast;ring,
    show 1 - ↑(v^2) = (↑(1-v^2:ℝ):ℂ) by push_cast;rfl,
    ← Complex.ofReal_cpow (sq_nonneg v),← Complex.ofReal_cpow hn,hr,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,coneWeight]
  congr 1
  field_simp

theorem coneWeight_half (hx : x < 1) :
    2 * (∫ v in Ioo (0:ℝ) 1, coneWeight x v) = coneBeta x := by
  have hd (v : ℝ) (_ : v ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt (fun y : ℝ => y^2) (2*v) (Ioo (0:ℝ) 1) v := by
    simpa using! ((hasDerivAt_id' v).fun_pow 2).hasDerivWithinAt (s := Ioo 0 1)
  have hi : InjOn (fun y : ℝ => y^2) (Ioo (0:ℝ) 1) :=
    fun _ ha _ hb e => by nlinarith [ha.1,hb.1]
  have hb : Complex.betaIntegral (↑(1/2:ℝ)) (↑(1-x:ℝ)) = (coneBeta x : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _
      (show 0 < (↑(1/2:ℝ):ℂ).re from by norm_num)
      (show 0 < (↑(1-x:ℝ):ℂ).re from sub_pos.mpr hx),← Complex.ofReal_add,
      Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,coneBeta,
      Complex.ofReal_div,Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← hb,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  conv_rhs => rw [← sq_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi]
  rw [← integral_const_mul,← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv => (beta_at_square x hv).symm

theorem coneWeight_interval (hx : x < 1) :
    IntervalIntegrable (coneWeight x) volume (-1) 1 := by
  have hi : IntervalIntegrable (coneWeight x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    by_contra hh
    have h := coneWeight_half hx
    rw [integral_undef hh,mul_zero] at h
    exact (coneBeta_pos hx).ne h
  have hi' : IntervalIntegrable (coneWeight x) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa [coneWeight] using! hi.symm
  exact hi'.trans hi

theorem coneWeight_integrable (hx : x < 1) :
    IntegrableOn (coneWeight x) (Ioo (-1:ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (coneWeight_interval hx)

theorem coneWeight_integral (hx : x < 1) :
    (∫ v in Ioo (-1:ℝ) 1, coneWeight x v) = coneBeta x := by
  have hi := coneWeight_interval hx
  have h₁ := hi.mono_set (show uIcc (-1:ℝ) 0 ⊆ uIcc (-1) 1 by
    rw [uIcc_of_le (by norm_num),uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num))
  have h₂ := hi.mono_set (show uIcc (0:ℝ) 1 ⊆ uIcc (-1) 1 by
    rw [uIcc_of_le (by norm_num),uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num))
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (coneWeight x)
  simp only [neg_zero,show ∀ v, coneWeight x (-v) = coneWeight x v by simp [coneWeight]] at he
  rw [← he,← two_mul,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  exact coneWeight_half hx

end Quench.Thermal
end
