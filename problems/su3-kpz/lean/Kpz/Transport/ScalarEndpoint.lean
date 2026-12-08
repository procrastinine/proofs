import Kpz.Transport.ScalarCurrent

/-! # Logarithmic critical current upper bound for the scalar model -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

private lemma fast_constant : (256/41 : ℝ) ≤ (16:ℝ) ^ (2/3:ℝ) := by
  apply (pow_le_pow_iff_left₀ (n := 3) (by norm_num) (by positivity) (by decide)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private lemma slow_weight_bound {x y v : ℝ} (h : Parameters x y) (hy2 : 2 ≤ y) (hv : 0 < v)
    (hsv : x^9/y^3 ≤ v) : beta x y ≤ v ^ (2/3:ℝ) := by
  have hx := h.x_pos; have hy := h.y_pos
  have hv' := Real.rpow_le_rpow (show 0 ≤ x^9/y^3 by positivity) hsv (by norm_num : (0:ℝ) ≤ 2/3)
  rw [Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hy.le] at hv'
  norm_num at hv'
  apply le_trans _ hv'
  unfold beta
  have hy4 : 2 ≤ y^4 := by nlinarith [pow_le_pow_right₀ h.y_ge (by norm_num : 1 ≤ 4)]
  have hb := h.slow_le
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ x^6 * y^2 by positivity) (sub_nonneg.mpr (hb.trans hy4))]

private lemma fast_weight_bound {x y v : ℝ} (h : Parameters x y) (hv : 0 < v) (hv1 : v ≤ 1)
    (hL : y^3 ≤ -6 * Real.log x) (hfv : 16*x^9*(y^3)^3 ≤ v) :
    256*(y^3)^3*x^6 ≤ 82 * v^(2/3:ℝ) * (1 - Real.log v) := by
  have hx := h.x_pos; have hy := h.y_pos
  have hlog := Real.log_nonpos hv.le hv1
  have hv0 : 0 < v^(2/3:ℝ) := Real.rpow_pos_of_pos hv _
  by_cases hvx : v ≤ x^3
  · have hz := Real.log_le_log hv hvx
    rw [Real.log_pow] at hz
    have hL' : y^3 ≤ 2*(1-Real.log v) := by push_cast at hz; linarith
    have hf := Real.rpow_le_rpow (show 0 ≤ 16*x^9*(y^3)^3 by positivity) hfv
      (by norm_num : (0:ℝ) ≤ 2/3)
    rw [show 16*x^9*(y^3)^3 = 16*(x^9*y^9) by ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul hx.le, ← Real.rpow_natCast_mul hy.le] at hf
    norm_num only [Nat.cast_ofNat, show (9:ℝ)*(2/3)=6 by norm_num, Real.rpow_ofNat] at hf
    have hm := mul_le_mul_of_nonneg_right fast_constant (show 0 ≤ x^6*y^6 by positivity)
    have hh : 256*(x^6*y^6) ≤ 41*v^(2/3:ℝ) := by nlinarith [hf,hm]
    calc 256*(y^3)^3*x^6 = (256*(x^6*y^6)) * y^3 := by ring
      _ ≤ (41*v^(2/3:ℝ)) * (2*(1-Real.log v)) := by gcongr
      _ = _ := by ring
  · have hvx' := Real.rpow_le_rpow (show 0 ≤ x^3 by positivity) (le_of_not_ge hvx) (by norm_num : (0:ℝ) ≤ 2/3)
    rw [← Real.rpow_natCast_mul hx.le] at hvx'
    norm_num at hvx'
    have hx3 : x^3 ≤ x^2 := pow_le_pow_of_le_one hx.le h.x_le (by decide)
    calc 256*(y^3)^3*x^6 = 16 * x^3 * (16*(x^3*y^9)) := by ring
      _ ≤ 16 * x^3 * 1 := by gcongr; exact h.fast_small
      _ ≤ 82 * v^(2/3:ℝ) * (1-Real.log v) := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hv0.le hlog]

private lemma atom_ball_le {a w v B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B)
    (hh : w ≤ v → a ≤ B) :
    (ENNReal.ofReal a • Measure.dirac w : Measure ℝ) (Icc (-v) v) ≤ ENNReal.ofReal B := by
  by_cases h : w ∈ Icc (-v) v
  · simpa [Measure.smul_apply, Measure.dirac_apply', measurableSet_Icc, h] using ENNReal.ofReal_le_ofReal (hh h.2)
  · simp [Measure.smul_apply, Measure.dirac_apply', measurableSet_Icc, h]

theorem current_ball {x y v : ℝ} (h : Parameters x y) (hy : 2 ≤ y) (hv : 0 < v) (hv1 : v ≤ 1)
    (hL : y^3 ≤ -6*Real.log x) :
    I x y (Icc (-v) v) ≤ ENNReal.ofReal (86 * v^(2/3:ℝ) * (1-Real.log v)) := by
  have hx := h.x_pos; have hy' := h.y_pos; have hL' := Real.log_nonpos hv.le hv1
  let z := v^(2/3:ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hv _
  have hsol : 0 ≤ 41*z*(1-Real.log v) := by positivity [show 0 < 1-Real.log v by linarith]
  have hs := atom_ball_le (show 0 ≤ x^9/y^3 by positivity) (show 0 ≤ z/2 by positivity)
    (fun hv' => div_le_div_of_nonneg_right (slow_weight_bound h hy hv hv') (by norm_num : (0:ℝ) ≤ 2))
  have hf := atom_ball_le (show 0 ≤ 16*x^9*(y^3)^3 by positivity) hsol
    (fun hv' => by dsimp [z]; linarith [fast_weight_bound h hv hv1 hL hv'] :
      16*x^9*(y^3)^3 ≤ v → 128*(y^3)^3*x^6 ≤ 41*z*(1-Real.log v))
  let b := Icc (-v) v
  let ν := band (-(1/3:ℝ)) (x^9*y^3) (x^6)
  let η := band (-(1/3:ℝ)) (x^6) 1
  have hbg : (ENNReal.ofReal (amplitude x y) • ν + ENNReal.ofReal (2/3) • η : Measure ℝ) b
      ≤ ENNReal.ofReal (3*z/2) := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    calc _ ≤ ν b + η b := by
          apply add_le_add <;> apply mul_le_of_le_one_left'
          · simpa using ENNReal.ofReal_le_ofReal h.amp_le
          · simpa using ENNReal.ofReal_le_ofReal (by norm_num : (2/3:ℝ) ≤ 1)
      _ = band (-(1/3:ℝ)) (x^9*y^3) 1 b := by
        rw [← Measure.add_apply, band_add h.cut_le (pow_le_one₀ hx.le h.x_le)]
      _ ≤ band (-(1/3:ℝ)) 0 v univ := band_le_on_ball (by positivity) hv.le _
      _ = _ := by
        rw [band_univ le_rfl hv.le (Or.inl (by norm_num))]
        norm_num only [show -(1/3:ℝ)+1=2/3 by norm_num, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),sub_zero]
        congr 1; dsimp [z]; ring
  have hhalf : positiveCurrent (x^6) (x^9) (y^3) (amplitude x y) (beta x y) b ≤
      ENNReal.ofReal (z/2 + 41*z*(1-Real.log v) + 3*z/2) := by
    rw [positiveCurrent,add_assoc _ _ (ENNReal.ofReal (2/3) • _),Measure.add_apply,Measure.add_apply,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hsol]
    exact add_le_add (add_le_add hs hf) hbg
  rw [I,current,symm_apply _ measurableSet_Icc,ball_preimage_neg]
  refine (add_le_add hhalf hhalf).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ 86*z*(1-Real.log v)
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hz.le hL']

end Kpz.Transport.Scalar
