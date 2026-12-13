import Kpz.Profile.WaveFrequency
import Kpz.Profile.LimitDamped

/-!
# Two width scales in the cosine approximation

The first moment of the frequency error controls a change of width. To
truncate the rapidities it is better to control the sine of the phase at
the narrower width. That control follows from a second comparison at the
full width, where the quadratic moment of the phase is smaller.
-/
noncomputable section
open Real Matrix MeasureTheory
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Joint estimates in the spectral state at a fixed momentum. The
unscaled frequency is w. The wide and narrow approximants a and u and
the rapidity truncation v include the factor N³. The real damping loss
in the exponential is e. -/
structure TruncationBounds (q : Matrix (Fin d) (Fin d) ℂ) (α C N k : ℝ)
    (μ : Measure Ω) (w a u v e : Ω → ℝ) : Prop where
  measurable : Measurable w
  marginal : μ.map w = Sk q k
  first : Integrable (fun z => |w z*N^3 - u z|) μ
  first_le : (∫ z, |w z*N^3 - u z| ∂μ) ≤ C*log (2*N)^7 * Dk k^2 * N^(4-α) + C*N^(-120:ℝ)
  wide : Integrable (fun z => |w z*N^3 - a z|) μ
  wide_le : (∫ z, |w z*N^3 - a z| ∂μ) ≤ C*log (2*N)^7 * Dk k^2 * N^4 + C*N^(-120:ℝ)
  second : Integrable (fun z => a z^2) μ
  second_le : (∫ z, a z^2 ∂μ) ≤ C * Dk k^2 * N^4
  tail : Integrable (fun z => (u z-v z)^2) μ
  tail_le : (∫ z, (u z-v z)^2 ∂μ) ≤ C * Dk k^2 * N^(4-2*α)
  loss : Integrable e μ
  loss_le : (∫ z, e z ∂μ) ≤ C * Dk k^2 * N^(4-α)

/-- The phase energy at u can replace its second moment. -/
lemma weighted_cosine_difference (u v : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    |cos u - cos v| ≤ R⁻¹*(1-cos u) + R*(u-v)^2 := by
  have hp := zero_lt_one.trans_le hR
  have ht : |cos u - cos v| ≤ (u-v)^2/2 + |sin u| * |u-v| := by
    have he : cos u-cos v = cos u*(1-cos (u-v)) - sin u*sin (u-v) := by
      have h := cos_sub u (u-v)
      rw [sub_sub_cancel] at h
      linarith
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _))
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (cos_le_one _)) (abs_cos_le_one _)).trans
      (by linarith only [Real.one_sub_sq_div_two_le_cos (x := u-v)])
  have hs : |sin u|^2 ≤ 2*(1-cos u) := by
    rw [sq_abs]
    nlinarith only [sin_sq_add_cos_sq u,sq_nonneg (1-cos u)]
  apply ht.trans
  rw [inv_mul_eq_div,← sub_le_iff_le_add,le_div_iff₀ hp]
  nlinarith only [sq_nonneg (|sin u|-R*|u-v|),hs,
    congrArg (fun z => R^2*z) (sq_abs (u-v)),
    mul_nonneg (show 0 ≤ R^2-R by nlinarith) (sq_nonneg (u-v))]

private lemma damped_replacement (w a u v : ℝ) {e R : ℝ} (he : 0 ≤ e) (hR : 1 ≤ R) :
    |cos w - exp (-e)*cos v| ≤
      2*|w-u| + R⁻¹*(|w-a| + a^2) + R*(u-v)^2 + e := by
  have hp := zero_lt_one.trans_le hR
  have h₁ : 1-cos u ≤ |w-u| + (|w-a|+a^2) := by
    linarith only [(abs_le.mp (abs_cos_sub_cos_le w u)).2,
      (abs_le.mp (abs_cos_sub_cos_le w a)).1,Real.one_sub_sq_div_two_le_cos (x := a),
      sq_nonneg a]
  have h₂ : R⁻¹*|w-u| ≤ |w-u| := mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hR)
  refine (abs_sub_le _ (cos v) _).trans (add_le_add ?_ (damped_pointwise v he).2)
  refine (abs_sub_le _ (cos u) _).trans ((add_le_add
    (abs_cos_sub_cos_le w u) (weighted_cosine_difference u v hR)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ R⁻¹),h₂]

variable {α C N k : ℝ} {μ : Measure Ω} {w a u v e : Ω → ℝ}

lemma damped_cosine_integrable [IsProbabilityMeasure μ] (hv : Measurable v) (he : Measurable e)
    (he' : ∀ z, 0 ≤ e z) : Integrable (fun z => exp (-(e z))*cos (v z)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (he' z)))

theorem TruncationBounds.cosine_error [IsProbabilityMeasure μ]
    (h : TruncationBounds q α C N k μ w a u v e) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hC : 0 < C) (ha : 0 < α) (hn : 1 ≤ N) (hl : 1 ≤ log (2*N))
    (hv : Measurable v) (he : Measurable e) (he' : ∀ z, 0 ≤ e z) :
    |chargeCos q k (N^3) - ∫ z, exp (-(e z))*cos (v z) ∂μ| ≤
      6*C*log (2*N)^7 * Dk k^2 * N^(4-α) + 3*C*N^(-120:ℝ) := by
  have hN := zero_lt_one.trans_le hn
  have hlog := zero_lt_one.trans_le hl
  let R := N^α
  have hR : 1 ≤ R := Real.one_le_rpow hn ha.le
  have hR' := zero_lt_one.trans_le hR
  have hphys : chargeCos q k (N^3) = ∫ z, cos (w z*N^3) ∂μ := by
    rw [chargeCos_integral hH h0 htr,← h.marginal,integral_map h.measurable.aemeasurable
      (by fun_prop)]
  have hi : Integrable (fun z => |w z*N^3 - a z| + a z^2) μ := h.wide.add h.second
  have hi' : Integrable (fun z => 2*|w z*N^3 - u z| + R⁻¹*(|w z*N^3-a z|+a z^2)) μ :=
    (h.first.const_mul _).add (hi.const_mul _)
  have hi'' : Integrable (fun z => 2*|w z*N^3-u z| + R⁻¹*(|w z*N^3-a z|+a z^2)
      + R*(u z-v z)^2) μ := hi'.add (h.tail.const_mul _)
  have ht : |chargeCos q k (N^3) - ∫ z, exp (-(e z))*cos (v z) ∂μ| ≤
      2*(∫ z, |w z*N^3-u z| ∂μ) + R⁻¹*((∫ z, |w z*N^3 - a z| ∂μ) + ∫ z, a z^2 ∂μ)
        + R*(∫ z, (u z-v z)^2 ∂μ) + ∫ z, e z ∂μ := by
    have hw := h.measurable
    rw [hphys,← integral_sub (cosine_integrable (by fun_prop))
      (damped_cosine_integrable hv he he'),← Real.norm_eq_abs,← integral_const_mul,
      ← integral_add h.wide h.second,← integral_const_mul,← integral_const_mul,
      ← integral_add (h.first.const_mul _) (hi.const_mul _),
      ← integral_add hi' (h.tail.const_mul _),← integral_add hi'' h.loss]
    refine norm_integral_le_of_norm_le (hi''.add h.loss) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact damped_replacement _ _ _ _ (he' z) hR
  have h₁ : R⁻¹*N^4 = N^(4-α) := by
    unfold R
    rw [← Real.rpow_neg hN.le,← Real.rpow_natCast,← Real.rpow_add hN]
    norm_num
    ring_nf
  have h₂ : R*N^(4-2*α) = N^(4-α) := by
    unfold R
    rw [← Real.rpow_add hN]
    ring_nf
  have h₃ : R⁻¹*(C*N^(-120:ℝ)) ≤ C*N^(-120:ℝ) :=
    mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hR)
  have hs : C*Dk k^2*N^(4-α) ≤ C*log (2*N)^7*Dk k^2*N^(4-α) := by
    gcongr
    exact le_mul_of_one_le_right hC.le (one_le_pow₀ hl)
  apply ht.trans
  apply (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.first_le (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (add_le_add h.wide_le h.second_le)
      (by positivity : 0 ≤ R⁻¹))) (mul_le_mul_of_nonneg_left h.tail_le hR'.le)) h.loss_le).trans
  linarith only [h₃,hs,congrArg (fun z => C*log (2*N)^7*Dk k^2*z) h₁,
    congrArg (fun z => C*Dk k^2*z) h₁, congrArg (fun z => C*Dk k^2*z) h₂]

end Kpz.Profile
