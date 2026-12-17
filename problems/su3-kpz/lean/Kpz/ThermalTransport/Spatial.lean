import Kpz.ThermalTransport.Correlation

/-!
# The thermal spatial exponents

For moments of order strictly less than two we use the whole interval
of small momenta in the lower arc. At order two one can pass directly
to zero momentum, at each fixed observation time. The upper and lower
parts have separate proofs, so that an upper bound remains available if
the overlap providing the lower arc vanishes.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology
open Kpz.Transport (weight weight_nonneg momentNormalizer momentNormalizer_pos kernelMajorant
  kernelMajorant_integrable)

namespace Kpz.ThermalTransport

/-- A quadratic upper estimate near zero and a constant estimate everywhere
give an upper bound for the fractional kernel after rescaling the momentum. -/
theorem fractional_upper {p a C : ℝ} (hp : 0 < p) (hp' : p < 2) (ha : 0 < a)
    {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ k, 0 ≤ f k)
    (hu : ∀ k, f k ≤ C * min ((a*k)^2) 2) :
    IntegrableOn (fun k => f k * weight p k) (Ioi 0) ∧
    (∫ k in Ioi 0, f k * weight p k) ≤ C * (∫ k in Ioi 0, kernelMajorant p k) * a^p := by
  have hi := ((integrableOn_Ioi_comp_mul_left_iff (kernelMajorant p) 0 ha).mpr
    (by simpa using kernelMajorant_integrable hp hp')).const_mul (C*a^(1+p))
  have hb (k : ℝ) : f k * weight p k ≤ C*a^(1+p) * kernelMajorant p (a*k) := by
    apply le_trans (mul_le_mul_of_nonneg_right (hu k) (weight_nonneg p k))
    simp only [kernelMajorant, weight, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg k)]
    have h : a ^ (1+p) * a ^ (-1-p) = 1 := by
      rw [← Real.rpow_add ha, show 1+p+(-1-p) = 0 by ring, Real.rpow_zero]
    exact le_of_eq (by linear_combination -C * min ((a*k)^2) 2 * |k| ^ (-1-p) * h)
  have hi' : IntegrableOn (fun k => f k * weight p k) (Ioi 0) := by
    apply hi.mono' (by unfold weight; fun_prop)
    exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (hn k) (weight_nonneg _ _))]
      exact hb k
  refine ⟨hi', (integral_mono hi' hi hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ ha, mul_zero, smul_eq_mul,
    show 1+p=p+1 by ring, Real.rpow_add_one ha.ne' p]
  field_simp

/-- A quadratic lower bound on $0<k\le r$ suffices at every order below two. -/
theorem fractional_lower {p b r : ℝ} (hp' : p < 2) (hr : 0 < r)
    {f : ℝ → ℝ} (hf : IntegrableOn (fun k => f k * weight p k) (Ioi 0))
    (hn : ∀ k, 0 ≤ f k) (hl : ∀ k, 0 < k → k ≤ r → b*k^2 ≤ f k) :
    b * (r^(2-p) / (2-p)) ≤ ∫ k in Ioi 0, f k * weight p k := by
  have hh : -1 < 1-p := by linarith
  have hI : IntegrableOn (fun k : ℝ => k^(1-p)) (Ioc 0 r) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hh).1
  have hsub : Ioc 0 r ⊆ Ioi (0:ℝ) := fun _ hk => hk.1
  calc _ = ∫ k in Ioc 0 r, b * k^(1-p) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le, integral_rpow (.inl hh),
            show 1-p+1=2-p by ring, Real.zero_rpow (sub_pos.mpr hp').ne',sub_zero]
    _ ≤ ∫ k in Ioc 0 r, f k * weight p k := by
      apply setIntegral_mono_on (hI.const_mul _) (hf.mono_set hsub) measurableSet_Ioc
      intro k hk
      calc b * k^(1-p) = b * k^2 * weight p k := by
              rw [weight, abs_of_pos hk.1, mul_assoc, ← Real.rpow_two, ← Real.rpow_add hk.1,
                show (2:ℝ)+(-1-p)=1-p by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hl k hk.1 hk.2) (weight_nonneg _ _)
    _ ≤ _ := setIntegral_mono_set hf (ae_of_all _ fun k =>
      mul_nonneg (hn k) (weight_nonneg _ _)) (ae_of_all _ fun _ h => hsub h)

namespace Correlation

variable (Y : Correlation) {X : Spectrum}

/-- Before using any current estimates the Ward identity supplies a quadratic
bound with a constant that may grow as $t^2$. -/
theorem integrable_moment_kernel (hf : Y.HasTransform X.S) {p : ℝ} (hp : 0 < p)
    (hp' : p < 2) (t : ℝ) :
    IntegrableOn (fun k => X.departure k t * weight p k) (Ioi 0) := by
  obtain ⟨B,hB⟩ := X.spinBound
  obtain ⟨M,hM,hI⟩ := X.currentBound
  let C := max (M*(t^2/2)) B
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine (fractional_upper hp hp' one_pos (Y.continuous_departure hf t).measurable
    (fun k => X.departure_nonneg k t) (C := C) ?_).1
  intro k
  rw [one_mul, mul_min_of_nonneg _ _ hC]
  refine le_min ?_ ((X.departure_le_mass k t).trans
    (mul_le_mul_of_nonneg_right ((hB k).trans (le_max_right ..)) (by norm_num)))
  calc _ ≤ ∫ ω : ℝ, ω^2 * (t^2/2) ∂X.S k := by
          apply integral_mono (X.integrable_departure k t) ((X.spin_sq_integrable k).mul_const _)
          intro ω
          dsimp only
          nlinarith [Real.one_sub_sq_div_two_le_cos (x := ω*t)]
    _ = (X.I k).real univ * (t^2/2) * Dk k^2 := by
      have hw := setIntegral_sq_of_ward (X.ward k) univ MeasurableSet.univ
      rw [Measure.restrict_univ] at hw
      rw [integral_mul_const,hw,Measure.real]
      ring
    _ ≤ _ := mul_le_mul
      ((mul_le_mul_of_nonneg_right (hI k) (by positivity : 0 ≤ t^2/2)).trans (le_max_left ..))
      (Dk_sq_le k) (sq_nonneg _) hC

/-- Upper spatial estimate with any positive loss in the length exponent,
including the second moment. -/
theorem spatial_upper (hf : Y.HasTransform X.S) (hA : UpperArc X.currentMass)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : ℝ, 0 < U ∧ ∀ t : ℝ, 1 ≤ t → Y.moment p t ≤ U * t^((2/3+δ)*p) := by
  obtain ⟨C,hC,hU⟩ := X.departure_upper hA hd
  rcases hp'.eq_or_lt with rfl | hp2
  · refine ⟨2*C, by positivity, fun t ht => ?_⟩
    have ht' := zero_lt_one.trans_le ht
    have hb : ∀ᶠ k in 𝓝[≠] (0:ℝ), X.departure k t / k^2 ≤ C * (t^(2/3+δ))^2 := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      have hk0 : k ≠ 0 := hk
      rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
      exact (hU t ht k).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hC.le)
    have h := le_of_tendsto (Y.tendsto_second hf t) hb
    rw [Real.rpow_mul ht'.le, Real.rpow_two]
    linarith
  have hnorm := momentNormalizer_pos hp hp2
  let U := C * (∫ k in Ioi 0, kernelMajorant p k) / momentNormalizer p
  refine ⟨max U 1,zero_lt_one.trans_le (le_max_right ..),fun t ht => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  have hu := (fractional_upper hp hp2 (rpow_pos_of_pos ht' _)
    (Y.continuous_departure hf t).measurable (fun k => X.departure_nonneg k t) (hU t ht)).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left U 1) (rpow_nonneg ht'.le _))
  dsimp only [U]
  rw [div_mul_eq_mul_div, le_div_iff₀ hnorm, Real.rpow_mul ht'.le,
    mul_comm (Y.moment _ _), Y.moment_formula hf hp hp2]
  exact hu

/-- Lower spatial estimate by integrating on the full shrinking arc.
At order two, curvature gives the same power with the same choice of loss. -/
theorem spatial_lower (hf : Y.HasTransform X.S) (hA : LowerArc X.currentMass)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) {δ : ℝ} (hd : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in atTop,
      L * t^(2-(2/3+δ)*(3-p)) ≤ Y.moment p t := by
  obtain ⟨c,hc,_,hL⟩ := X.departure_lower hA hd
  rcases hp'.eq_or_lt with rfl | hp2
  · refine ⟨2*c, by positivity, ?_⟩
    filter_upwards [hL,eventually_gt_atTop (0:ℝ)] with t ht ht'
    have hr : 0 < c*t^(-(2/3+δ)) := by positivity
    have hb : ∀ᶠ k in 𝓝[≠] (0:ℝ), c*t^(-(2/3+δ)) * t^2 ≤ X.departure k t / k^2 := by
      filter_upwards [self_mem_nhdsWithin,eventually_small_momentum hr] with k hk hkr
      have hk0 : k ≠ 0 := hk
      exact (le_div_iff₀ (by positivity : 0 < k^2)).mpr (ht k hkr)
    have h := ge_of_tendsto (Y.tendsto_second hf t) hb
    rw [show 2-(2/3+δ)*(3-2)=-(2/3+δ)+2 by ring, Real.rpow_add ht',Real.rpow_two]
    linarith
  have hnorm := momentNormalizer_pos hp hp2
  have hp' := sub_pos.mpr hp2
  refine ⟨c^(3-p) / (2-p) / momentNormalizer p, by positivity,?_⟩
  filter_upwards [hL,eventually_gt_atTop (0:ℝ)] with t ht ht'
  let r := c*t^(-(2/3+δ))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hl := fractional_lower hp2 hr (Y.integrable_moment_kernel hf hp hp2 t)
    (fun k => X.departure_nonneg k t) (b := r*t^2)
    (fun k hk hk' => ht k (by rwa [abs_of_pos hk]))
  rw [← Y.moment_formula hf hp hp2] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ hnorm,mul_comm (Y.moment _ _)]
  refine le_trans (le_of_eq ?_) hl
  have hrp : r * r^(2-p) = r^(3-p) := by
    rw [show 3-p = (2-p)+1 by ring, Real.rpow_add_one hr.ne',mul_comm]
  rw [show r*t^2*(r^(2-p)/(2-p))=t^2*(r*r^(2-p))/(2-p) by ring,
    hrp,show r=c*t^(-(2/3+δ)) from rfl,Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul ht'.le, sub_eq_add_neg (2:ℝ) ((2/3+δ)*(3-p)),
    Real.rpow_add ht', Real.rpow_two, neg_mul]
  ring

/-- The first law in un:eq:laws, for all spatial orders through two. -/
theorem spatial_log_limit (hf : Y.HasTransform X.S) (hA : Arcs X.currentMass)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 2) :
    Tendsto (fun t => log (Y.moment p t) / log t) atTop (𝓝 (2*p/3)) := by
  apply log_limit_atTop (x := id) tendsto_id
  · intro ε he
    have hden : 0 < 3-p := by linarith
    obtain ⟨L,hL,h⟩ := Y.spatial_lower hf hA.lower hp hp' (div_pos he hden)
    rw [show 2-(2/3+ε/(3-p))*(3-p)=2*p/3-ε by field_simp; ring] at h
    exact ⟨L,hL,h⟩
  · intro ε he
    obtain ⟨U,hU,h⟩ := Y.spatial_upper hf hA.upper hp hp' (div_pos he hp)
    rw [show (2/3+ε/p)*p=2*p/3+ε by field_simp] at h
    exact ⟨U,hU,(eventually_ge_atTop 1).mono h⟩

end Correlation
end Kpz.ThermalTransport
