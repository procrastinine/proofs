import Kpz.Profile.WaveFrequencyDual

/-!
# Constraints on the limiting line shape

The two row overlaps retain their relative phase in the scaling
limit. This gives a family of lower bounds for square-root tests of
the absolute frequency. Taking the coefficient of linear growth at
the optimal width and rapidity gives a lower bound on the first
absolute moment.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Frequency

lemma norm_bound {x y z E : ℝ} (he : 0 ≤ E)
    (h : x^2+y^2 ≤ (1+z^2)*E^2) :
    ‖(x:ℂ) + Complex.I*(y:ℂ)‖ / Real.sqrt (1+z^2) ≤ E := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,Real.sq_sqrt (by positivity)]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  linarith

lemma real_part_le (x y : ℝ) : x ≤ ‖(x:ℂ)+Complex.I*(y:ℂ)‖ := by
  have he := (le_abs_self _).trans (Complex.abs_re_le_norm ((x:ℂ)+Complex.I*(y:ℂ)))
  simpa using he

lemma slope_le {M L : ℝ} (h : ∀ β : ℝ, 0 < β → 1+β*L ≤ (β*M+1)*Real.sqrt 2) :
    L ≤ M*Real.sqrt 2 := by
  by_contra! hl
  let β := (Real.sqrt 2 + 1)/(L-M*Real.sqrt 2)
  have hd := sub_pos.mpr hl
  have hβ : 0 < β := div_pos (by positivity) hd
  have he : β*(L-M*Real.sqrt 2) = Real.sqrt 2 + 1 := div_mul_cancel₀ _ hd.ne'
  linarith only [he,h β hβ]

end Frequency

/-- The full rectangular bound, valid for either sign of the
rapidity and of the frequency test. -/
theorem StrongLimit.frequency_constraint_rectangle (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) {α : ℝ} (hα : 0 < α) (r β : ℝ) :
    let V := r^2 + 1/4
    let c := Optical.varianceRatio d a
    ‖((1+2*β*r*α*c/V:ℝ):ℂ) + Complex.I*((α^2*(V-c):ℝ):ℂ)‖ /
      Real.sqrt (1+α^4*V^2) ≤ ∫ x, Real.sqrt (1+β^2*x^2) ∂μ := by
  intro V c
  have hh := Optical.rectangular_dual_limit h hd hH h0 ht hμ ha₁ ha hα r β
  have he : 0 ≤ ∫ x, Real.sqrt (1+β^2*x^2) ∂μ := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hp : (α^2)^2 = α^4 := by ring
  rw [show α^4*V^2 = (α^2*V)^2 by rw [mul_pow,hp]]
  exact Frequency.norm_bound he (by rw [mul_pow (α^2),mul_pow (α^2),hp]; exact hh)

/-- The full two-parameter bound, valid for either sign of the
rapidity and of the frequency test. -/
theorem StrongLimit.frequency_constraint (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {α : ℝ} (hα : 0 < α) (r β : ℝ) :
    let V := r^2 + 1/4
    let m := (d:ℝ)+1
    ‖((1+2*β*r*α/(m*V):ℝ):ℂ) + Complex.I*((α^2*(V-1/m):ℝ):ℂ)‖ /
      Real.sqrt (1+α^4*V^2) ≤ ∫ x, Real.sqrt (1+β^2*x^2) ∂μ := by
  simpa only [Optical.varianceRatio_one hd,mul_one_div,div_div] using
    h.frequency_constraint_rectangle hd hH h0 ht hμ le_rfl (show 1 ≤ d by omega) hα r β

theorem StrongLimit.frequency_first_rectangle_test (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) (β : ℝ) :
    1+β*(8*Real.sqrt (2/3)/3*Optical.varianceRatio d a*Real.sqrt 2) ≤ (∫ x, Real.sqrt (1+β^2*x^2) ∂μ)*Real.sqrt 2 := by
  let r := Real.sqrt 2 / 4
  let α := 2*Real.sqrt (2/3)
  let V := r^2+1/4
  let c := Optical.varianceRatio d a
  have hα : 0 < α := by unfold α; positivity
  have hr : V = 3/8 := by
    unfold V r
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : 1+α^4*V^2 = 2 := by
    rw [hr,show α^4 = (α^2)^2 by ring]
    unfold α
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have he := h.frequency_constraint_rectangle hd hH h0 ht hμ ha₁ ha hα r β
  have hl := (div_le_div_of_nonneg_right
    (Frequency.real_part_le _ _) (Real.sqrt_nonneg _)).trans
      he
  change (1+2*β*r*α*c/V)/Real.sqrt (1+α^4*V^2) ≤ _ at hl
  rw [hs,div_le_iff₀ (by positivity)] at hl
  refine le_trans (le_of_eq ?_) hl
  rw [hr]
  unfold r α c
  field_simp
  ring

theorem StrongLimit.frequency_first_test (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) (β : ℝ) :
    1+β*(bd d*Real.sqrt 2) ≤ (∫ x, Real.sqrt (1+β^2*x^2) ∂μ)*Real.sqrt 2 := by
  simpa only [Optical.varianceRatio_one hd,mul_one_div,div_div,bd] using
    h.frequency_first_rectangle_test hd hH h0 ht hμ le_rfl (show 1 ≤ d by omega) β

theorem StrongLimit.frequency_first_rectangle (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    {a : ℕ} (ha₁ : 1 ≤ a) (ha : a ≤ d) :
    8*Real.sqrt (2/3)/3*Optical.varianceRatio d a ≤ freqMoment μ 1 := by
  have hi : Integrable abs (μ : Measure ℝ) := by
    simpa only [Real.rpow_one] using
      (h.frequency_moment hd hH h0 ht hμ zero_lt_one (by norm_num)).1
  refine le_of_mul_le_mul_right (Frequency.slope_le ?_) (by positivity : 0 < Real.sqrt 2)
  intro β hβ
  refine (h.frequency_first_rectangle_test hd hH h0 ht hμ ha₁ ha β).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa only [abs_of_pos hβ] using Frequency.sqrt_integral_le hi β

theorem StrongLimit.frequency_first_lower (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    bd d ≤ freqMoment μ 1 := by
  simpa only [Optical.varianceRatio_one hd,mul_one_div,div_div,bd] using
    h.frequency_first_rectangle hd hH h0 ht hμ le_rfl (show 1 ≤ d by omega)

/-- Using a rectangle of height equal to the integer part of d/2
gives a lower bound that is independent of the number of colours. -/
theorem StrongLimit.frequency_first_uniform (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    2*Real.sqrt (2/3)/3 ≤ freqMoment μ 1 := by
  have hb := h.frequency_first_rectangle hd hH h0 ht hμ
    (show 1 ≤ d/2 by omega) (show d/2 ≤ d by omega)
  refine le_trans ?_ hb
  calc
    _ = 8*Real.sqrt (2/3)/3*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Optical.varianceRatio_half hd) (by positivity)

end Kpz.Profile
