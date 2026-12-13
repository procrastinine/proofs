module

public import Kpz.Profile.WaveSquareAngular

/-!
# Projection from a slightly larger circle

The variation of a loop is a contour projection. Its absolute kernel
has only a logarithmic cost when the two circles approach each other.
The contour angle is measured from the projected point.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Contour

variable {t r L : ℝ}

def factor (r t : ℝ) := ‖Complex.exp (Complex.I * t) - r‖⁻¹

private lemma radial (hl : 1 ≤ L) (hr : r ≤ exp (-(1/(110*L)))) :
    1/(111*L) ≤ 1-r := by
  have hl' := zero_lt_one.trans_le hl
  have he := Real.add_one_le_exp (1/(110*L))
  have hx : r ≤ (1/(110*L)+1)⁻¹ := by
    rw [Real.exp_neg] at hr
    exact hr.trans (inv_anti₀ (by positivity) he)
  have hi : (1/(110*L)+1)⁻¹ + 1/(111*L) ≤ 1 := by
    field_simp
    linarith
  linarith

private lemma pointwise (hl : 1 ≤ L) (hr₀ : 0 ≤ r) (hr : r ≤ exp (-(1/(110*L))))
    (ht : |t| ≤ π) : factor r t ≤ 5 * (|t| + 1/(200*L))⁻¹ := by
  have hl' := zero_lt_one.trans_le hl
  let z := Complex.exp (Complex.I * t)
  have hh := radial hl hr
  have hu : 0 < 1-r := lt_of_lt_of_le (by positivity) hh
  have hd : 1-r ≤ ‖z - r‖ := by
    have hf := norm_sub_norm_le z (r:ℂ)
    simpa [z,Complex.norm_exp_I_mul_ofReal,abs_of_nonneg hr₀] using hf
  have hc : ‖z - 1‖ ≤ 2*‖z - r‖ := by
    have hf := norm_sub_le_norm_sub_add_norm_sub z (r:ℂ) 1
    have hx : ‖(r:ℂ) - 1‖ = 1-r := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    linarith only [hd,hf,hx]
  have hb : 2*|t| ≤ π*‖z - 1‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,sq_abs]
    norm_num
    exact Angular.chord ht
  have he : |t| + 1/(200*L) ≤ 5 * ‖z - r‖ := by
    have ha : 1/(200*L) ≤ 1/(111*L) := by gcongr; norm_num
    linarith only [ha,hh,hd,hb,mul_le_mul_of_nonneg_left hc pi_pos.le,
      mul_le_mul_of_nonneg_right pi_lt_four.le (norm_nonneg (z - (r:ℂ)))]
  unfold factor
  rw [← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ (hu.trans_le hd) (by positivity)).mpr (by simpa using he)

private lemma integral_majorant {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioc (-π) π, (|t| + a)⁻¹) = 2 * log ((π+a)/a) := by
  have hc : Continuous (fun t : ℝ => (|t| + a)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  have h₁ : (∫ t in (0:ℝ)..π, (|t|+a)⁻¹) = log ((π+a)/a) := by
    calc
      _ = ∫ t in (0:ℝ)..π, (t+a)⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_pos.le]
        intro t ht
        simp [abs_of_nonneg ht.1]
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹),zero_add,
          integral_inv_of_pos ha (by positivity)]
  have h₂ : (∫ t in -π..(0:ℝ), (|t|+a)⁻¹) = log ((π+a)/a) := by
    have hf := intervalIntegral.integral_comp_neg (a:=0) (b:=π) (fun t : ℝ => (|t| + a)⁻¹)
    simp only [neg_zero,abs_neg] at hf
    exact hf.symm.trans h₁
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), h₁,h₂,two_mul]

theorem mass (hL : 10^27 ≤ L) (hr₀ : 0 ≤ r) (hr : r ≤ exp (-(1/(110*L)))) :
    ∫ t in Ioc (-π) π, factor r t ≤ (2*π) * (2*log L) := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hl' := zero_lt_one.trans hl
  let a := 1/(200*L)
  have ha : 0 < a := by unfold a; positivity
  have hc : Continuous (fun t : ℝ => (|t| + a)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  have hi : IntegrableOn (fun t : ℝ => (|t|+a)⁻¹) (Ioc (-π) π) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (norm_nonneg _)) (hi.const_mul 5) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pointwise hl.le hr₀ hr (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [integral_const_mul,integral_majorant ha]
  have hs : (π+a)/a ≤ 10^3*L := by
    unfold a
    field_simp
    linarith only [hl,mul_le_mul_of_nonneg_right pi_lt_four.le hl'.le]
  have he := Real.log_le_log (by positivity) hs
  have hg := Real.log_le_log (by positivity) hL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at he
  rw [Real.log_pow] at hg
  norm_num at he hg
  linarith only [he,hg,mul_le_mul_of_nonneg_right pi_gt_three.le (log_pos hl).le,log_pos hl]

/-- The estimate applies directly to contours with values in the space
of square-integrable derivatives, so no independence of factors is needed. -/
theorem projection {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {D : ℝ → H} {c : ℂ} {M : ℝ}
    (hL : 10^27 ≤ L) (hr₀ : 0 ≤ r) (hr : r ≤ exp (-(1/(110*L))))
    (hc : ‖c‖ ≤ 3) (hm : 0 ≤ M) (hD : ∀ t, |t| ≤ π → ‖D t‖ ≤ M) :
    ‖(c / (2*π:ℂ)) • (∫ t in Ioc (-π) π, (Complex.exp (Complex.I*t) - r)⁻¹ • D t)‖
      ≤ 6 * log L * M := by
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hn : ∀ t : ℝ, Complex.exp (Complex.I*t) - r ≠ 0 := by
    intro t he
    have he' := congrArg norm (sub_eq_zero.mp he)
    rw [Complex.norm_exp_I_mul_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr₀] at he'
    have hb : 0 < 1-r := lt_of_lt_of_le (by have : 0 < L := zero_lt_one.trans hl; positivity)
      (radial hl.le hr)
    linarith
  have hi : IntegrableOn (factor r) (Ioc (-π) π) :=
    (show Continuous (factor r) from Continuous.inv₀ (by fun_prop)
      (fun t => norm_ne_zero_iff.mpr (hn t))).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  rw [norm_smul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,
    Complex.norm_ofNat]
  apply le_trans (mul_le_mul (div_le_div_of_nonneg_right hc (by positivity))
    (norm_integral_le_integral_norm _) (norm_nonneg _) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
      (hi.mul_const M) ?_) (by positivity)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖(Complex.exp (Complex.I*t) - r)⁻¹ • D t‖ ≤ factor r t * M
    rw [norm_smul,norm_inv]
    exact mul_le_mul_of_nonneg_left (hD t (abs_le.mpr ⟨ht.1.le,ht.2⟩)) (by positivity)
  · rw [integral_mul_const]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mass hL hr₀ hr) hm) (by positivity))
    field_simp
    ring_nf
    exact le_rfl

end Kpz.Profile.UniformColour.Certificate.Square.Contour
