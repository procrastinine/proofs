import Kpz.Transport.ScalarContinuous

/-! # The moving spectral gap and continuity off zero momentum -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

lemma abs_compare_null {x y : ℝ} (h : Parameters x y) {B : Set ℝ} (hB : MeasurableSet B)
    (hBe : (fun w : ℝ => -w) ⁻¹' B = B)
    (hs : x^9/y^3 ∉ B) (hf : 16*x^9*(y^3)^3 ∉ B)
    (hc : ∀ z ∈ B, z < x^9*y^3) : I x y B = 0 := by
  have hband {r : ℝ} (hr : x^9*y^3 ≤ r) (s : ℝ) : band (-(1/3:ℝ)) r s B = 0 := by
    apply band_null_of_disjoint
    exact Set.disjoint_left.mpr fun z hz hi => (hc z hz).not_ge (hr.trans hi.1.le)
  rw [I,current,symm_apply _ hB,hBe]
  simp only [positiveCurrent,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hB,
    hband le_rfl,hband h.cut_le,Set.indicator_of_notMem hs,Set.indicator_of_notMem hf,smul_zero,add_zero]

lemma slow_le_cut {x y : ℝ} (h : Parameters x y) : x^9/y^3 ≤ x^9*y^3 := by
  have hy : 1 ≤ y^3 := one_le_pow₀ h.y_ge
  calc x^9/y^3 ≤ x^9 := div_le_self (by positivity [h.x_pos]) hy
       _ ≤ _ := le_mul_of_one_le_right (by positivity [h.x_pos]) hy

lemma cut_le_fast {x y : ℝ} (h : Parameters x y) : x^9*y^3 ≤ 16*x^9*(y^3)^3 := by
  have H : y^3 ≤ (y^3)^3 := by rw [← pow_mul]; exact pow_le_pow_right₀ h.y_ge (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left H (show 0 ≤ x^9 by positivity [h.x_pos]),show 0 ≤ x^9*(y^3)^3 by positivity [h.x_pos,h.y_pos]]

theorem moving_gap {x y : ℝ} (h : Parameters x y) :
    S x y {w : ℝ | x^9/y^3 < |w| ∧ |w| < x^9*y^3} = 0 := by
  have hx := h.x_pos; have hy := h.y_pos
  apply withDensity_absolutelyContinuous
  apply abs_compare_null (B := {w : ℝ | x^9/y^3 < |w| ∧ |w| < x^9*y^3}) h ((measurableSet_lt measurable_const measurable_abs).inter
    (measurableSet_lt measurable_abs measurable_const)) (by ext z; simp)
  · simp [abs_of_nonneg (show 0 ≤ x^9/y^3 by positivity)]
  · intro hw
    have ht := hw.2
    rw [abs_of_nonneg (show 0 ≤ 16*x^9*(y^3)^3 by positivity)] at ht
    exact (cut_le_fast h).not_gt ht
  · exact fun z hz => (le_abs_self z).trans_lt hz.2

lemma away_from_zero {x y c : ℝ} (h : Parameters x y) (hc : c ≤ x^9/y^3) :
    ∀ᵐ w ∂I x y, c ≤ |w| := by
  have hx := h.x_pos; have hy := h.y_pos
  apply ae_iff.mpr
  apply abs_compare_null h ((measurableSet_le measurable_const measurable_abs).compl) (by ext z; simp)
  · simpa [abs_of_nonneg (show 0 ≤ x^9/y^3 by positivity)] using hc
  · simpa [abs_of_nonneg (show 0 ≤ 16*x^9*(y^3)^3 by positivity)] using
      hc.trans ((slow_le_cut h).trans (cut_le_fast h))
  · intro z hz
    exact (le_abs_self z).trans_lt ((lt_of_not_ge hz).trans_le (hc.trans (slow_le_cut h)))

private def chargeTest (c : ℝ) (hc : 0 < c) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w => f w / (max c |w|)^2)
    (f.continuous.div (by fun_prop) (fun w => pow_ne_zero 2 (hc.trans_le (le_max_left _ _)).ne'))
    (‖f‖/c^2) (fun w => by
      rw [norm_div,Real.norm_of_nonneg (sq_nonneg _)]
      exact div_le_div₀ (norm_nonneg _) (f.norm_coe_le_norm _) (sq_pos_of_pos hc)
        (pow_le_pow_left₀ hc.le (le_max_left _ _) 2))

private lemma chargeTest_eq {x y c : ℝ} (h : Parameters x y) (hc : 0 < c) (hcut : c ≤ x^9/y^3)
    (f : ℝ →ᵇ ℝ) : ∫ w, f w ∂S x y = (x^6)^2 * ∫ w, chargeTest c hc f w ∂I x y := by
  rw [S,charge,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [away_from_zero h hcut] with w hw
  change (ENNReal.ofReal ((x^6)^2/w^2)).toReal * f w = (x^6)^2 * (f w/(max c |w|)^2)
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_right hw,sq_abs]
  ring

theorem tendsto_S {ι : Type*} {l : Filter ι} {X Y : ι → ℝ} {x y : ℝ}
    (hX : Tendsto X l (𝓝 x)) (hY : Tendsto Y l (𝓝 y)) (h : Parameters x y)
    (hXY : ∀ᶠ i in l, Parameters (X i) (Y i)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ w, f w ∂S (X i) (Y i)) l (𝓝 (∫ w, f w ∂S x y)) := by
  let c := x^9/y^3/2
  have hx := h.x_pos; have hy := h.y_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : c < x^9/y^3 := by dsimp [c]; linarith [show 0 < x^9/y^3 by positivity]
  rw [chargeTest_eq h hc hs.le f]
  apply (((hX.pow 6).pow 2).mul (tendsto_I hX hY h hXY (chargeTest c hc f))).congr'
  filter_upwards [hXY, ((hX.pow 9).div (hY.pow 3) (by positivity)).eventually_const_le hs]
    with i hi hi'
  exact (chargeTest_eq hi hc hi' f).symm

end Kpz.Transport.Scalar
