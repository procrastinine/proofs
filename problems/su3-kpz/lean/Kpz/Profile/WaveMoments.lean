import Kpz.Profile.WaveLimits
import Kpz.Experiment.CountingMomentsVariance

/-!
# Fractional spatial moments and transfer variance

The difference of two charge responses is bounded both by two and by a small
multiple of momentum squared. Dilation of this minimum gives the error for
every fractional moment without a moving cutoff. The argument applies to the
signed spatial correlations.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.CurrentBound Kpz.Experiment
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ} {ℓ : ℝ}

/-- The fractional moment of the spatial profile in Fourier variables, for orders in (0,2). -/
def momentCoefficient (G : ℝ → ℝ) (ℓ : ℝ) : ℝ :=
  (∫ k in Ioi 0, (1 - response G k) * weight ℓ k) / momentNormalizer ℓ

private lemma weight_scale {a : ℝ} (ha : 0 < a) (ℓ : ℝ) (f : ℝ → ℝ) :
    (fun k : ℝ => f (a*k) * weight ℓ k) =
      fun k => a ^ (1+ℓ) * (f (a*k) * weight ℓ (a*k)) := by
  funext k
  have h : a ^ (1+ℓ) * a ^ (-1-ℓ) = 1 := by
    rw [← Real.rpow_add ha, show 1+ℓ+(-1-ℓ) = 0 by ring, Real.rpow_zero]
  simp only [weight, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg k)]
  linear_combination -(f (a*k) * |k|^(-1-ℓ)) * h

private lemma weight_integral_scale {a : ℝ} (ha : 0 < a) (ℓ : ℝ) (f : ℝ → ℝ) :
    (∫ k in Ioi 0, f (a*k) * weight ℓ k) = a^ℓ * ∫ k in Ioi 0, f k * weight ℓ k := by
  rw [weight_scale ha ℓ f, integral_const_mul, integral_comp_mul_left_Ioi
    (fun k => f k * weight ℓ k) 0 ha, mul_zero, smul_eq_mul, add_comm 1 ℓ,
    Real.rpow_add_one ha.ne']
  field_simp

private lemma scaled_majorant {a : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) :
    IntegrableOn (fun k : ℝ => min ((a*k)^2) 2 * weight ℓ k) (Ioi 0) ∧
    (∫ k in Ioi 0, min ((a*k)^2) 2 * weight ℓ k) = a^ℓ * ∫ k in Ioi 0, kernelMajorant ℓ k := by
  refine ⟨?_, weight_integral_scale ha ℓ (fun k => min (k^2) 2)⟩
  have he := ((integrableOn_Ioi_comp_mul_left_iff (kernelMajorant ℓ) 0 ha).mpr
    (by simpa using kernelMajorant_integrable hℓ hℓ₂)).const_mul (a ^ (1+ℓ))
  rw [weight_scale ha ℓ (fun k => min (k^2) 2)]
  exact he

/-- Dilation of the signed spatial moment identity to physical time. -/
lemma spatial_moment_dilation (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) {t : ℝ} (ht : 0 < t) :
    (∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) =
      (∫ k in Ioi 0, departure q (k / t^(2/3:ℝ)) t * weight ℓ k) / momentNormalizer ℓ := by
  obtain ⟨_, _, hc⟩ := exists_concrete_chain hd
  obtain ⟨X, _, _, hct⟩ := hc q hH h0 htr
  let a := t ^ (2/3:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have he : a^ℓ = t ^ (2*ℓ/3) := by
    unfold a
    rw [← Real.rpow_mul ht.le]
    congr 1
    ring
  have hx := spatialMoment_formula X hℓ hℓ₂ t
  unfold spatialMoment Ckt at hx
  rw [hct] at hx
  have hi := weight_integral_scale (inv_pos.mpr ha) ℓ (fun k => departure q k t)
  simp only [inv_mul_eq_div, Real.inv_rpow ha.le] at hi
  rw [hi, he, show (∫ k in Ioi 0, departure q k t * weight ℓ k) = _ from hx.symm]
  have hm := momentNormalizer_pos hℓ hℓ₂
  field_simp

namespace StrongLimit

theorem bounded (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) : ∃ A : ℝ, 2 ≤ A ∧ ∀ p : ℝ, G p ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine ⟨max 2 C, le_max_left _ _, fun p => ?_⟩
  by_cases hp : |p| ≤ 1
  · exact (le_abs_self _).trans ((show |G p| ≤ C from hC p (abs_le.mp hp)).trans (le_max_right _ _))
  · have hp' : 1 ≤ p^2 := by nlinarith [sq_abs p]
    have he := (abs_le.mp (h.response_bounds hd hH h0 htr p)).1
    unfold response at he
    exact (le_mul_of_one_le_left (h.nonneg p) hp').trans
      (le_trans (by linarith only [he] : p^2 * G p ≤ 2) (le_max_left _ _))

theorem integrable_moment (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) :
    IntegrableOn (fun k : ℝ => (1 - response G k) * weight ℓ k) (Ioi 0) := by
  obtain ⟨A, hA, hu⟩ := h.bounded hd hH h0 htr
  have hi := (kernelMajorant_integrable hℓ hℓ₂).const_mul A
  have hm : Measurable (fun k : ℝ => (1 - response G k) * weight ℓ k) := by
    have hr := h.response_continuous.measurable
    unfold weight
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with k
  have hl := h.nonneg k
  have hb := (abs_le.mp (h.response_bounds hd hH h0 htr k)).1
  have he : 0 ≤ 1 - response G k := by rw [response, sub_sub_cancel]; positivity
  rw [Real.norm_of_nonneg (mul_nonneg he (weight_nonneg _ _)), kernelMajorant, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ A)]
  refine le_min ?_ (by linarith)
  rw [response, sub_sub_cancel, mul_comm A]
  exact mul_le_mul_of_nonneg_left (hu k) (sq_nonneg k)

theorem momentCoefficient_pos (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) :
    0 < momentCoefficient G ℓ := by
  apply div_pos _ (momentNormalizer_pos hℓ hℓ₂)
  have hn (k : ℝ) : 0 ≤ (1 - response G k) * weight ℓ k := by
    rw [response, sub_sub_cancel]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg _)) (weight_nonneg _ _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hn)
    (h.integrable_moment hd hH h0 htr hℓ hℓ₂)).mpr
  obtain ⟨r, hr, hu⟩ := Metric.eventually_nhds_iff.mp
    ((h.continuous.tendsto 0).eventually (lt_mem_nhds (h.zero_pos hd hH h0 htr)))
  have hv : 0 < volume (Ioo (0:ℝ) r) := by simp [Real.volume_Ioo, hr]
  refine hv.trans_le (measure_mono fun k hk => ⟨?_, hk.1⟩)
  have hg : 0 < G k := hu (by rw [Real.dist_eq, sub_zero, abs_of_pos hk.1]; exact hk.2)
  change (1 - response G k) * weight ℓ k ≠ 0
  rw [response, sub_sub_cancel, weight]
  have hk' := hk.1
  positivity

/-- Two functions whose difference is at most a multiple of `min ((a k)²) 2` have close fractional
moments. -/
lemma moment_integral_error {a B : ℝ} (ha : 0 < a)
    (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : IntegrableOn g (Ioi 0)) (he : ∀ k, |f k - g k| ≤ B * (min ((a*k)^2) 2 * weight ℓ k)) :
    |(∫ k in Ioi 0, f k) - ∫ k in Ioi 0, g k| ≤
      B * (a^ℓ * ∫ k in Ioi 0, kernelMajorant ℓ k) := by
  obtain ⟨hi, hs⟩ := scaled_majorant ha hℓ hℓ₂
  have hB := hi.const_mul B
  have hb : ∀ᵐ k ∂volume.restrict (Ioi 0), ‖f k - g k‖ ≤ B * (min ((a*k)^2) 2 * weight ℓ k) :=
    .of_forall fun k => by rw [Real.norm_eq_abs]; exact he k
  have hd : Integrable (f - g) (volume.restrict (Ioi 0)) :=
    hB.mono' (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) hb
  have hi' : Integrable f (volume.restrict (Ioi 0)) := by
    simpa only [sub_add_cancel] using hd.add hg
  have hn := norm_integral_le_of_norm_le hB hb
  rwa [integral_sub hi' hg, integral_const_mul, hs, Real.norm_eq_abs] at hn

private lemma scaled_moment_error (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) {a B t : ℝ} (ht : 0 < t)
    (ha : 0 < a) (hB : 1 ≤ B)
    (he : ∀ k : ℝ, |chargeCos q (k / t^(2/3:ℝ)) t - response G k| ≤ B * (a*k)^2) :
    |(∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) - momentCoefficient G ℓ| ≤
      B * (a^ℓ * ∫ k in Ioi 0, kernelMajorant ℓ k) / momentNormalizer ℓ := by
  have hm := momentNormalizer_pos hℓ hℓ₂
  rw [spatial_moment_dilation hd hH h0 htr hℓ hℓ₂ ht, momentCoefficient, ← sub_div,
    abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  have hf : Measurable (fun k : ℝ => departure q (k / t^(2/3:ℝ)) t * weight ℓ k) := by
    have hc := (chargeCos_continuous hd hH h0 htr t).measurable
    have hw : Measurable (weight ℓ) := by unfold weight; fun_prop
    exact (measurable_const.sub (hc.comp (measurable_id.div_const _))).mul hw
  apply moment_integral_error ha hℓ hℓ₂ hf (h.integrable_moment hd hH h0 htr hℓ hℓ₂)
  intro k
  rw [← sub_mul, abs_mul, abs_of_nonneg (weight_nonneg ℓ k), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
  change |1 - chargeCos q _ _ - (1 - response G k)| ≤ _
  rw [sub_sub_sub_cancel_left, abs_sub_comm, mul_min_of_nonneg _ _ (zero_le_one.trans hB)]
  refine le_min (he k) ?_
  have hb := chargeCos_bounds hd hH h0 htr (k / t^(2/3:ℝ)) t
  exact (abs_sub _ _).trans (by linarith only [hB, h.response_bounds hd hH h0 htr k, hb])

/-- A uniform quotient error of order N to the power −c gives a fractional moment
error of order t to the power −ℓ min(c,4)/6. -/
theorem moment_rate_of_bound (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) {c C : ℝ} (hC : 0 < C)
    (hr : ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |wave q N p - G p| ≤ C * N ^ (-c)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in atTop,
      |(∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) - momentCoefficient G ℓ| ≤
        A * t ^ (-(ℓ * min c 4 / 6)) := by
  let J := ∫ k in Ioi 0, kernelMajorant ℓ k
  have hm := momentNormalizer_pos hℓ hℓ₂
  refine ⟨(8+C) * (|J|+1) / momentNormalizer ℓ, by positivity, ?_⟩
  have hn := tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), hn.eventually hr, hn.eventually_ge_atTop 1]
    with t ht hN hN'
  let N := t ^ (1/3:ℝ)
  have hNp : 0 < N := Real.rpow_pos_of_pos ht _
  let a := N ^ (-(min c 4 / 2))
  have ha : 0 < a := Real.rpow_pos_of_pos hNp _
  have ha₂ : a^2 = N ^ (-(min c 4)) := by
    unfold a
    rw [← Real.rpow_mul_natCast hNp.le]
    push_cast
    congr 1
    ring
  have haℓ : a^ℓ = t ^ (-(ℓ * min c 4 / 6)) := by
    unfold a N
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
    congr 1
    ring
  have he (k : ℝ) : |chargeCos q (k / t ^ (2/3:ℝ)) t - response G k| ≤ (8+C) * (a*k)^2 := by
    have hh := response_estimate hd hH h0 htr hC hN' hN k
    rw [scale_cube ht, scale_square ht] at hh
    apply hh.trans_eq
    rw [mul_pow, ha₂]
    unfold N
    ring
  apply (h.scaled_moment_error hd hH h0 htr hℓ hℓ₂ ht ha (by linarith) he).trans
  rw [← haℓ]
  calc _ ≤ (8+C) * (a^ℓ * (|J|+1)) / momentNormalizer ℓ := by
          gcongr
          exact (le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)
    _ = _ := by ring

theorem moment_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t : ℝ in atTop,
      |(∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) - momentCoefficient G ℓ| ≤ A * t^(-c) := by
  obtain ⟨c, _, hc, hC, hr⟩ := h.rate
  obtain ⟨A, hA, hE⟩ := h.moment_rate_of_bound hd hH h0 htr hℓ hℓ₂ hC hr
  exact ⟨ℓ * min c 4 / 6, A, by positivity, hA, hE⟩

theorem moment_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (hℓ : 0 < ℓ) (hℓ₂ : ℓ < 2) :
    Tendsto (fun t : ℝ => (∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3))
      atTop (𝓝 (momentCoefficient G ℓ)) := by
  obtain ⟨_, _, hc, _, hr⟩ := h.moment_rate hd hH h0 htr hℓ hℓ₂
  exact tendsto_of_power_rate hc hr

theorem bondVariance_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    Tendsto (fun t : ℝ => bondVariance q t / t^(2/3:ℝ)) atTop (𝓝 (momentCoefficient G 1)) := by
  simpa only [Real.rpow_one, mul_one, bondVariance] using
    h.moment_tendsto hd hH h0 htr (by norm_num : (0:ℝ) < 1) (by norm_num)

/-- Variance of the actual two-measurement transfer divided by the cube root of time. -/
theorem transfer_variance_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    Tendsto (fun t : ℝ => ProbabilityTheory.variance (fun j : ℝ => j / t^(1/3:ℝ))
      (transferLaw hH h0 htr |t| (abs_nonneg t) : Measure ℝ)) atTop
      (𝓝 (chi q * momentCoefficient G 1)) := by
  apply ((h.bondVariance_tendsto hd hH h0 htr).const_mul (chi q)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hs := scale_square ht
  simp only [div_eq_mul_inv] at hs
  simp only [div_eq_mul_inv, ProbabilityTheory.variance_mul_const, transferLaw_variance,
    inv_pow, hs, abs_of_pos ht, bondVariance, mul_assoc]

end StrongLimit
end Kpz.Profile
