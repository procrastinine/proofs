import Kpz.Profile.LimitInverse

/-!
# Time response at fixed rescaled momentum

The spatial response determines the rescaled frequency characteristic function
by dilation. Two trigonometric inequalities for the physical spectral measure
pass to this limit. They will give a second difference bound for the spatial
quotient without differentiating the limiting characteristic function.
-/
noncomputable section
open Real Matrix MeasureTheory Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

/-- The cosine response in time, at spatial parameter one. -/
def frequencyResponse (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  response G (|u| ^ (2/3 : ℝ))

@[simp] theorem frequencyResponse_zero (G : ℝ → ℝ) : frequencyResponse G 0 = 1 := by
  simp [frequencyResponse,response,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

lemma frequencyResponse_power (G : ℝ → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    1 - frequencyResponse G (p^(3/2:ℝ)) = p^2 * G p := by
  rw [frequencyResponse, abs_of_nonneg (by positivity), ← Real.rpow_mul hp]
  norm_num [response]

lemma frequencyResponse_le {A : ℝ} (h : ∀ p : ℝ, G p ≤ A) (u : ℝ) :
    1 - frequencyResponse G u ≤ A * |u|^(4/3:ℝ) := by
  rw [frequencyResponse, response, sub_sub_cancel, ← Real.rpow_mul_natCast (abs_nonneg _),
    show (2/3 : ℝ) * ↑(2:ℕ) = 4/3 by norm_num, mul_comm]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

lemma chargeCos_integral (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k t : ℝ) :
    chargeCos q k t = ∫ w, cos (w*t) ∂Sk q k := by
  let _ := (swapBond d).Sk_prob hH h0 htr k
  rw [integral_cos_eq_re_charFun, charFun_Sk_eq hH h0 htr, Complex.ofReal_re]
  rfl

lemma chargeCos_abs_time (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k u t : ℝ) :
    chargeCos q k (|u| * t) = chargeCos q k (u*t) := by
  rcases le_total 0 u with hu|hu
  · rw [abs_of_nonneg hu]
  · simp only [abs_of_nonpos hu, chargeCos_integral hH h0 htr, neg_mul, mul_neg, cos_neg]

theorem StrongLimit.frequency_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (u : ℝ) :
    Tendsto (fun N : ℝ => chargeCos q (1/N^2) (u*N^3)) atTop (𝓝 (frequencyResponse G u)) := by
  by_cases he : u = 0
  · rw [he, frequencyResponse_zero]
    refine tendsto_const_nhds.congr' (.of_forall fun N => ?_)
    let _ : IsProbabilityMeasure (Sk q (1/N^2)) := (swapBond d).Sk_prob hH h0 htr (1/N^2)
    simp only [chargeCos_integral hH h0 htr,zero_mul,mul_zero,cos_zero,integral_const,
      probReal_univ,one_smul]
  have hu := abs_pos.mpr he
  have hx : Tendsto (fun N : ℝ => |u|^(1/3:ℝ) * N) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  refine ((h.response_tendsto hd hH h0 htr (|u|^(2/3:ℝ))).comp hx).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  rw [Function.comp_apply,mul_pow,scale_square hu,mul_pow,scale_cube hu,
    chargeCos_abs_time hH h0 htr]
  have hp : 0 < |u|^(2/3:ℝ) := by positivity
  congr 1
  field_simp

private lemma sin_square_half (x : ℝ) : 1-cos x = 2*sin (x/2)^2 := by
  have h := cos_two_mul (x/2)
  rw [mul_div_cancel₀ x (by norm_num : (2:ℝ) ≠ 0)] at h
  linarith only [h,sin_sq_add_cos_sq (x/2)]

private lemma cosine_pair (x y a : ℝ) :
    2*a*(cos x-cos y) ≤ (1-cos (x+y)) + a^2*(1-cos (x-y)) := by
  rw [cos_sub_cos,sin_square_half,sin_square_half]
  nlinarith only [sq_nonneg (sin ((x+y)/2) + a*sin ((x-y)/2))]

private lemma cosine_pair_second (x y : ℝ) :
    |cos (x+y) + cos (x-y) - 2*cos x| ≤ 2*(1-cos y) := by
  rw [cos_add, cos_sub, show cos x*cos y - sin x*sin y + (cos x*cos y + sin x*sin y)
    - 2*cos x = -(2*(1-cos y))*cos x by ring,
    abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 2*(1-cos y) by linarith [cos_le_one y])]
  exact mul_le_of_le_one_right (by linarith [cos_le_one y]) (abs_cos_le_one _)

private lemma charge_first_difference (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k u v : ℝ) :
    (chargeCos q k u - chargeCos q k v)^2 ≤
      (1 - chargeCos q k (u+v)) * (1 - chargeCos q k (u-v)) := by
  let μ := Sk q k
  let _ : IsProbabilityMeasure μ := (swapBond d).Sk_prob hH h0 htr k
  let A := 1-chargeCos q k (u+v)
  let B := 1-chargeCos q k (u-v)
  let D := chargeCos q k u - chargeCos q k v
  have hd : ∀ a : ℝ, 0 ≤ B*(a*a) + (-2*D)*a + A := by
    intro a
    suffices 2*a*D ≤ A + a^2*B by linarith
    unfold D A B
    have hu := integrable_cos (μ := μ) u
    have hv := integrable_cos (μ := μ) v
    have hs : Integrable (fun w => 1-cos (w*(u+v))) μ :=
      (integrable_const _).sub (integrable_cos _)
    have ht : Integrable (fun w => 1-cos (w*(u-v))) μ :=
      (integrable_const _).sub (integrable_cos _)
    have h : (∫ w, 2*a*(cos (w*u)-cos (w*v)) ∂μ) ≤
        ∫ w, 1-cos (w*(u+v)) + a^2*(1-cos (w*(u-v))) ∂μ := by
      refine integral_mono ((hu.sub hv).const_mul _) (hs.add (ht.const_mul _)) ?_
      intro w
      simp only [mul_add w, mul_sub w]
      exact cosine_pair _ _ _
    rw [integral_const_mul,integral_sub hu hv,integral_add hs (ht.const_mul _),
      integral_const_mul,integral_sub (integrable_const _) (integrable_cos _),
      integral_sub (integrable_const _) (integrable_cos _),integral_const,probReal_univ,one_smul] at h
    simpa only [chargeCos_integral hH h0 htr, μ] using h
  have h := discrim_le_zero hd
  unfold discrim at h
  change D^2 ≤ A*B
  linarith

private lemma charge_second_difference (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    (k u v : ℝ) :
    |chargeCos q k (u+v) + chargeCos q k (u-v) - 2*chargeCos q k u| ≤
      2*(1 - chargeCos q k v) := by
  let μ := Sk q k
  let _ : IsProbabilityMeasure μ := (swapBond d).Sk_prob hH h0 htr k
  have hs := integrable_cos (μ := μ) (u+v)
  have ht := integrable_cos (μ := μ) (u-v)
  have hu := integrable_cos (μ := μ) u
  have hv := integrable_cos (μ := μ) v
  have hp : Integrable (fun w => cos (w*(u+v))+cos (w*(u-v))) μ := hs.add ht
  have hc : (∫ _ : ℝ, (1:ℝ) ∂μ) = 1 := by simp
  simp only [chargeCos_integral hH h0 htr]
  rw [← integral_add hs ht, ← integral_const_mul, ← integral_sub hp (hu.const_mul _),
    ← Real.norm_eq_abs, ← hc, ← integral_sub (integrable_const _) hv, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_const _).sub hv).const_mul _) ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,mul_add w,mul_sub w]
  exact cosine_pair_second _ _

theorem StrongLimit.frequency_first (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (u v : ℝ) :
    (frequencyResponse G u - frequencyResponse G v)^2 ≤
      (1-frequencyResponse G (u+v)) * (1-frequencyResponse G (u-v)) := by
  have H := h.frequency_tendsto hd hH h0 htr
  refine le_of_tendsto_of_tendsto' (((H u).sub (H v)).pow 2)
    ((tendsto_const_nhds.sub (H (u+v))).mul (tendsto_const_nhds.sub (H (u-v)))) fun N => ?_
  rw [add_mul u v,sub_mul u v]
  exact charge_first_difference hH h0 htr _ _ _

theorem StrongLimit.frequency_second (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (u v : ℝ) :
    |frequencyResponse G (u+v) + frequencyResponse G (u-v) - 2*frequencyResponse G u| ≤
      2*(1-frequencyResponse G v) := by
  have H := h.frequency_tendsto hd hH h0 htr
  refine le_of_tendsto_of_tendsto' (((H (u+v)).add (H (u-v))).sub ((H u).const_mul 2)).abs
    ((tendsto_const_nhds.sub (H v)).const_mul 2) fun N => ?_
  rw [add_mul,sub_mul]
  exact charge_second_difference hH h0 htr _ _ _

end Kpz.Profile
