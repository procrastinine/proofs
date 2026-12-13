import Kpz.Profile.ScatterOpticalTent
import Kpz.Profile.ScatterOpticalTilt

/-!
# Recovering an interval with a power error

A difference quotient in the radius of the triangular test lies
between the masses of the two intervals at its endpoints. For small
tilt, the density on either interval is almost constant. Combining
these facts transfers a bound on the moment transform directly to a
sharp frequency interval.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

variable {μ ν : Measure ℝ} {G : ℝ → ℝ} {a r B : ℝ}

private lemma tent_step (ha : 0 ≤ a) (r x : ℝ) :
    (Icc (-r) r).indicator (fun _ => a) x ≤ tent (r+a) x - tent r x ∧
    tent (r+a) x - tent r x ≤ (Icc (-(r+a)) (r+a)).indicator (fun _ => a) x := by
  simp only [tent,indicator_apply,mem_Icc,←abs_le]
  split_ifs <;> simp only [max_def] <;> split_ifs <;> constructor <;> linarith

private lemma tent_secant (μ : Measure ℝ) [IsFiniteMeasure μ] (ha : 0 ≤ a) (hr : 0 ≤ r) :
    a * μ.real (Icc (-r) r) ≤ (∫ x, tent (r+a) x ∂μ) - (∫ x, tent r x ∂μ) ∧
    (∫ x, tent (r+a) x ∂μ) - (∫ x, tent r x ∂μ) ≤ a * μ.real (Icc (-(r+a)) (r+a)) := by
  have hi : Integrable (fun x => tent (r+a) x - tent r x) μ :=
    (tent_integrable (add_nonneg hr ha)).sub (tent_integrable hr)
  have hl := integral_mono ((integrable_const _).indicator measurableSet_Icc)
    hi (fun x => (tent_step ha r x).1)
  have hu := integral_mono hi ((integrable_const _).indicator measurableSet_Icc)
    (fun x => (tent_step ha r x).2)
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_comm] at hl
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_comm] at hu
  rw [←integral_sub (tent_integrable (add_nonneg hr ha)) (tent_integrable hr)]
  exact ⟨hl,hu⟩

lemma tent_squeeze [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha : 0 < a) (hr : 0 ≤ r) (hr' : r+a ≤ 2)
    (he : ∀ x, 0 ≤ x → x ≤ 2 →
      |(∫ y, tent x y ∂μ) - ∫ y, tent x y ∂ν| ≤ B * a^4) :
    μ.real (Icc (-r) r) ≤ ν.real (Icc (-(r+a)) (r+a)) + 2 * B * a^3 := by
  apply le_of_mul_le_mul_left _ ha
  have hi := (tent_secant μ ha.le hr).1
  have hj := (tent_secant ν ha.le hr).2
  have hx := (abs_le.mp (he r hr (by linarith))).1
  have hy := (abs_le.mp (he (r+a) (by linarith) hr')).2
  linarith

lemma tilt_squeeze (ha : 0 < a) (ha' : a ≤ 1/2) (hr : 0 ≤ r) (hr' : r+a ≤ 2)
    (hμ : Integrable (kernT a) μ) (hν : Integrable (kernT a) ν)
    (hf : μ (Icc (-r) r) < ∞) (hg : ν (Icc (-(r+a)) (r+a)) < ∞)
    (he : ∀ x, 0 ≤ x → x ≤ 2 →
      |(∫ y, tent x y ∂tilt μ a) - ∫ y, tent x y ∂tilt ν a| ≤ B * a^4) :
    (1-a)*μ.real (Icc (-r) r) ≤ ν.real (Icc (-(r+a)) (r+a)) + 2 * B * a := by
  have := tilt_finite hμ
  have := tilt_finite hν
  have hl := tilt_interval_lower hμ ha.le ha' (by linarith) hf
  have hu := tilt_interval_upper hν hg
  have hc := tent_squeeze ha hr hr' he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith

private lemma transfer (ha : 0 < a) (ha' : a ≤ 1/2)
    (hg : 0 < G 0) (hμ : Integrable (kernT a) μ) [IsFiniteMeasure μ]
    {C : ℝ} (hc : μ.real (Icc (-1) 1) ≤ C)
    (he : ∀ x, 0 ≤ x → x ≤ 2 →
      |(∫ y, tent x y ∂tilt μ a) - ∫ y, tent x y ∂tilt (limitMeasure G) a| ≤ B * a^4) :
    |μ.real (Icc (-1) 1) - 3 * coefficient G| ≤ (C + 6*coefficient G + 2*B)*a := by
  have hν := (limit_kernel hg a).1
  have hD := coefficient_pos hg
  have hC : 0 ≤ C := measureReal_nonneg.trans hc
  have hu := tilt_squeeze ha ha' zero_le_one (by linarith) hμ hν
    (measure_lt_top _ _) (limit_interval_finite hg (by linarith)) he
  have hl := tilt_squeeze ha ha' (show 0 ≤ 1-a by linarith) (by linarith) hν hμ
    (limit_interval_finite hg (by linarith)) (measure_lt_top _ _) (B := B)
    (fun x hx hx' => by rw [abs_sub_comm]; exact he x hx hx')
  rw [sub_add_cancel,limit_interval hg (by linarith)] at hl
  rw [limit_interval hg (by linarith)] at hu
  have hp : (1+a)^(2/3:ℝ) ≤ 1+a := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+a)
      (by norm_num : (2/3:ℝ) ≤ 1)
  have hm : 1-a ≤ (1-a)^(2/3:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1-a)
      (by linarith) (by norm_num : (2/3:ℝ) ≤ 1)
  rw [abs_le]
  constructor
  · have hw := mul_le_mul_of_nonneg_left hm (by exact mul_nonneg (by linarith) (by positivity) : 0 ≤ (1-a)*(3*coefficient G))
    linarith [mul_nonneg hC ha.le,mul_nonneg hD.le (sq_nonneg a)]
  · linarith [mul_le_mul_of_nonneg_left hp hD.le,
      mul_le_mul_of_nonneg_left hc ha.le, mul_nonneg hD.le ha.le]

/-- If the normalized transforms agree up to a quadratic error
of size a¹⁶, then the unit intervals agree up to order a. -/
theorem unit_interval [IsFiniteMeasure μ] (ha : 0 < a) (hg : 0 < G 0)
    {C : ℝ} (hc : μ.real (Icc (-1) 1) ≤ C) (hb : 0 ≤ B)
    (he : ∀ t, |(∫ x, kernT t x ∂μ) - 2*G 0*|t|^(4/3:ℝ)| ≤ B*a^16*(1+t^2)) :
    |μ.real (Icc (-1) 1) - 3 * coefficient G| ≤
      (2*C + 6*coefficient G + 2*tentConstant*(4*G 0 + 3*B))*a := by
  have hC : 0 ≤ C := measureReal_nonneg.trans hc
  have hD := coefficient_pos hg
  have hT := tentConstant_pos
  have hB : 0 < 4*G 0 + 3*B := by linarith
  by_cases ha' : a ≤ 1/2
  · have hν (t : ℝ) := (limit_kernel hg t).1
    have := tilt_finite (μ := μ) (finite_kernel a)
    have := tilt_finite (hν a)
    refine le_trans (transfer ha ha' hg (finite_kernel a) hc
      (B := tentConstant*(4*G 0 + 3*B)) ?_) ?_
    · intro x hx hx'
      have ha1 : a ≤ 1 := by linarith
      have ha4 : a^4 ≤ 1 := pow_le_one₀ ha.le ha1
      apply tent_bound hx hx' (pow_pos ha 4) ha4 hB.le
      · intro t
        have hn : (tilt (limitMeasure G) a).real univ ≤ 2*G 0 := by
          rw [tilt_mass,(limit_kernel hg _).2]
          exact mul_le_of_le_one_right (by positivity)
            (by simpa only [abs_of_pos ha] using Real.rpow_le_one ha.le ha1 (by norm_num : (0:ℝ) ≤ 4/3))
        have hm : (tilt μ a).real univ ≤ 2*G 0 + 2*B := by
          rw [tilt_mass]
          have hx := (abs_le.mp (he a)).2
          rw [tilt_mass,(limit_kernel hg _).2] at hn
          have hi := mul_le_of_le_one_right hb (pow_le_one₀ ha.le ha1 : a^16 ≤ 1)
          have hj := mul_le_of_le_one_right (by positivity : 0 ≤ B*a^16)
            (pow_le_one₀ ha.le ha1 : a^2 ≤ 1)
          linarith
        exact (abs_sub _ _).trans ((add_le_add
          ((Complex.abs_re_le_norm _).trans (norm_charFun_le t))
          ((Complex.abs_re_le_norm _).trans (norm_charFun_le t))).trans (by linarith))
      intro t
      have hi := tilt_difference (μ := μ) finite_kernel hν
        (by positivity : 0 ≤ B*a^16) (fun t => by rw [(limit_kernel hg _).2]; exact he t)
        (by rw [abs_of_pos ha]; exact ha1) t
      refine hi.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [← pow_mul, show 4*4=(16:ℕ) by rfl]
      linarith [mul_pos hg (pow_pos ha 16)]
    · exact mul_le_mul_of_nonneg_right (by linarith) ha.le
  have hzero : 0 ≤ μ.real (Icc (-1) 1) := measureReal_nonneg
  have ht : 0 ≤ 2*tentConstant*(4*G 0 + 3*B)*a := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end Kpz.Profile.Optical
