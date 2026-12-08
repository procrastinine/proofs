import Kpz.Transport.CutFourier
import Kpz.LaxChain.Transfer

/-!
# Brillouin-zone integrals on the Euler scale

Generic facts used in the proof of thm:hidden.

* `integral_brillouin_scale`: the substitution `k = ξ/t` in `∫ dk/2π` over `(-π, π]`.
* `tendsto_mul_Dk_div`, `mul_Dk_div_ge`: `t D_{ξ/t} → |ξ|` as `t → ∞`, and `t D_{ξ/t} ≥ 2|ξ|/π`
  for `|ξ| ≤ πt`.
* `tendsto_window_Dk`: dominated convergence for `∫_{|ξ| ≤ πt} N_t(ξ)/(t D_{ξ/t})² dξ` when
  `0 ≤ N_t ≤ A` and `N_t ≤ B (t D_{ξ/t})²`.
* `integral_ker_eq`: `∫_ℝ (1 - cos y)/y² dy = π` (the kernel `Kpz.ker`), from the Fejér identity
  `∫ (1 - cos nk)/(1 - cos k) dk/2π = n` (`Kpz.Transport.fejerQ_coeff`).
* `integral_two_sub_two_cos_div_sq`: `∫_ℝ (2 - 2cos ωξ)/ξ² dξ = 2π|ω|`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology MeasureTheory Set Real Kpz.Transport

namespace Kpz.Singlet

lemma continuous_Dk : Continuous Dk := by
  unfold Dk; fun_prop

/-- The substitution `k = ξ/t`: `∫ f dk/2π = (2π)⁻¹ ∫_{|ξ| ≤ πt} f(ξ/t)/t dξ`. -/
lemma integral_brillouin_scale (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ k, f k ∂brillouin = (2 * π)⁻¹ * ∫ ξ in Ioc (-(π * t)) (π * t), f (ξ / t) / t := by
  have hp : 0 < π * t := mul_pos pi_pos ht
  unfold brillouin
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div f ht.ne', smul_eq_mul,
    show -(π * t) / t = -π by field_simp, show π * t / t = π by field_simp,
    mul_div_cancel_left₀ _ ht.ne']

/-- `t D_{ξ/t} ≥ 2|ξ|/π` for `|ξ| ≤ πt` (Jordan's inequality). -/
lemma mul_Dk_div_ge {t ξ : ℝ} (ht : 0 < t) (hξ : |ξ| ≤ π * t) :
    2 / π * |ξ| ≤ t * Dk (ξ / t) := by
  have h : |ξ / t| ≤ π := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]; exact hξ
  have h2 := Dk_ge_abs_jordan h
  rw [abs_div, abs_of_pos ht] at h2
  calc 2 / π * |ξ| = t * (2 / π * (|ξ| / t)) := by field_simp
    _ ≤ t * Dk (ξ / t) := mul_le_mul_of_nonneg_left h2 ht.le

/-- `t D_{ξ/t} → |ξ|` as `t → ∞`. -/
lemma tendsto_mul_Dk_div (ξ : ℝ) : Tendsto (fun t => t * Dk (ξ / t)) atTop (𝓝 |ξ|) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [Dk]
  have hu : Tendsto (fun t : ℝ => ξ / 2 / t) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_ne_zero (div_ne_zero hξ two_ne_zero) ht.ne'
  have h := ((tendsto_sin_div_nhdsNE_zero.comp hu).abs).const_mul |ξ|
  rw [abs_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hξ' : 0 < |ξ| := abs_pos.2 hξ
  simp only [Function.comp_def, Dk]
  rw [show ξ / t / 2 = ξ / 2 / t by ring, abs_div, abs_div (ξ / 2) t, abs_div ξ 2, abs_of_pos ht,
    abs_two]
  field_simp

/-- **Dominated convergence on the windows `|ξ| ≤ πt`.** If `0 ≤ N_t(ξ) ≤ A`,
`N_t(ξ) ≤ B (t D_{ξ/t})²` on the window and `N_t(ξ) → G(ξ)` for `ξ ≠ 0`, then
`∫_{|ξ| ≤ πt} N_t(ξ)/(t D_{ξ/t})² dξ → ∫ G(ξ)/ξ² dξ`, and `G(ξ)/ξ²` is integrable. -/
theorem tendsto_window_Dk {N : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hN : ∀ t, Measurable (N t))
    (hlim : ∀ ξ, ξ ≠ 0 → Tendsto (fun t => N t ξ) atTop (𝓝 (G ξ)))
    (hb : ∀ t, 0 < t → ∀ ξ, |ξ| ≤ π * t →
      0 ≤ N t ξ ∧ N t ξ ≤ A ∧ N t ξ ≤ B * (t * Dk (ξ / t)) ^ 2) :
    Integrable (fun ξ => G ξ / ξ ^ 2) ∧
      Tendsto (fun t => ∫ ξ in Ioc (-(π * t)) (π * t), N t ξ / (t * Dk (ξ / t)) ^ 2) atTop
        (𝓝 (∫ ξ, G ξ / ξ ^ 2)) := by
  set C := A * π ^ 2 / 4 + B with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ t, 0 < t → ∀ ξ, |ξ| ≤ π * t →
      0 ≤ N t ξ / (t * Dk (ξ / t)) ^ 2 ∧ N t ξ / (t * Dk (ξ / t)) ^ 2 ≤ C * (1 + ξ ^ 2)⁻¹ := by
    intro t ht ξ hξ
    obtain ⟨h0, h1, h2⟩ := hb t ht ξ hξ
    have hD0 : 0 ≤ (t * Dk (ξ / t)) ^ 2 := sq_nonneg _
    refine ⟨div_nonneg h0 hD0, ?_⟩
    rcases hD0.eq_or_lt with hD | hD
    · rw [← hD, div_zero]; positivity
    have hge := mul_Dk_div_ge ht hξ
    have hD' : 4 / π ^ 2 * ξ ^ 2 ≤ (t * Dk (ξ / t)) ^ 2 := by
      have : (2 / π * |ξ|) ^ 2 ≤ (t * Dk (ξ / t)) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      calc 4 / π ^ 2 * ξ ^ 2 = (2 / π * |ξ|) ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ _ := this
    have hξD : ξ ^ 2 ≤ π ^ 2 / 4 * (t * Dk (ξ / t)) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hD' (by positivity : (0 : ℝ) ≤ π ^ 2 / 4)
      have hp : π ^ 2 / 4 * (4 / π ^ 2 * ξ ^ 2) = ξ ^ 2 := by field_simp
      linarith
    have hx1 : N t ξ / (t * Dk (ξ / t)) ^ 2 ≤ B := by rw [div_le_iff₀ hD]; exact h2
    have hx2 : N t ξ / (t * Dk (ξ / t)) ^ 2 * ξ ^ 2 ≤ A * π ^ 2 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      nlinarith [mul_le_mul h1 hξD (sq_nonneg ξ) hA0]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_add, mul_one]
    linarith
  set F : ℝ → ℝ → ℝ := fun t => (Ioc (-(π * t)) (π * t)).indicator
    (fun ξ => N t ξ / (t * Dk (ξ / t)) ^ 2) with hF
  have hFd : ∀ t ξ, F t ξ = (Ioc (-(π * t)) (π * t)).indicator
      (fun ξ => N t ξ / (t * Dk (ξ / t)) ^ 2) ξ := fun t ξ => rfl
  have hmeas : ∀ t, Measurable (F t) := fun t =>
    ((hN t).div (((continuous_const.mul (continuous_Dk.comp
      (continuous_id.div_const t))).pow 2).measurable)).indicator measurableSet_Ioc
  have hwin : ∀ t, 0 < t → ∀ ξ, ξ ∈ Ioc (-(π * t)) (π * t) → |ξ| ≤ π * t := fun t ht ξ hξ =>
    abs_le.2 ⟨hξ.1.le, hξ.2⟩
  have hFb : ∀ t, 0 < t → ∀ ξ, 0 ≤ F t ξ ∧ F t ξ ≤ C * (1 + ξ ^ 2)⁻¹ := by
    intro t ht ξ
    by_cases hξ : ξ ∈ Ioc (-(π * t)) (π * t)
    · rw [hFd, indicator_of_mem hξ]; exact key t ht ξ (hwin t ht ξ hξ)
    · rw [hFd, indicator_of_notMem hξ]; exact ⟨le_rfl, by positivity⟩
  have hFl : ∀ ξ, ξ ≠ 0 → Tendsto (fun t => F t ξ) atTop (𝓝 (G ξ / ξ ^ 2)) := by
    intro ξ hξ
    have h := (hlim ξ hξ).div ((tendsto_mul_Dk_div ξ).pow 2) (by positivity)
    rw [sq_abs] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (|ξ| / π)] with t ht
    have ht' : |ξ| < π * t := by rwa [div_lt_iff₀' pi_pos] at ht
    have hmem : ξ ∈ Ioc (-(π * t)) (π * t) := ⟨by linarith [neg_abs_le ξ], (le_abs_self ξ).trans ht'.le⟩
    rw [hFd, indicator_of_mem hmem]; rfl
  have hae : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
  have hbi : Integrable (fun ξ : ℝ => C * (1 + ξ ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C
  refine ⟨?_, ?_⟩
  · have hm : AEStronglyMeasurable (fun ξ => G ξ / ξ ^ 2) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun t => (hmeas t).aestronglyMeasurable)
        (hae.mono fun ξ hξ => hFl ξ hξ)
    refine hbi.mono' hm (hae.mono fun ξ hξ => ?_)
    have h1 : ∀ᶠ t in atTop, F t ξ ≤ C * (1 + ξ ^ 2)⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with t ht using (hFb t ht ξ).2
    have h0 : ∀ᶠ t in atTop, 0 ≤ F t ξ := by
      filter_upwards [eventually_gt_atTop 0] with t ht using (hFb t ht ξ).1
    rw [Real.norm_of_nonneg (ge_of_tendsto (hFl ξ hξ) h0)]
    exact le_of_tendsto (hFl ξ hξ) h1
  · have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (fun ξ : ℝ => C * (1 + ξ ^ 2)⁻¹) (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable)
      (by
        filter_upwards [eventually_gt_atTop 0] with t ht
        refine Eventually.of_forall fun ξ => ?_
        rw [Real.norm_of_nonneg (hFb t ht ξ).1]
        exact (hFb t ht ξ).2) hbi (hae.mono fun ξ hξ => hFl ξ hξ)
    refine h.congr fun t => ?_
    rw [hF, integral_indicator measurableSet_Ioc]

/-- `(1 - cos(nk))/(1 - cos k) = D_{nk}²/D_k²`. -/
lemma fejerQ_eq_Dk (n : ℕ) (k : ℝ) : fejerQ n k = Dk (n * k) ^ 2 / Dk k ^ 2 := by
  rw [fejerQ, Dk_sq, Dk_sq]
  rcases eq_or_ne (1 - cos k) 0 with h | h
  · have h' : 2 - 2 * cos k = 0 := by linarith
    rw [h, h', div_zero, div_zero]
  · rw [show 2 - 2 * cos (n * k) = 2 * (1 - cos (n * k)) by ring,
      show 2 - 2 * cos k = 2 * (1 - cos k) by ring, mul_div_mul_left _ _ two_ne_zero]

/-- `∫_ℝ (1 - cos y)/y² dy = π`. -/
theorem integral_ker_eq : ∫ y, ker y = π := by
  obtain ⟨-, h⟩ := tendsto_window_Dk (N := fun _ ξ => Dk ξ ^ 2) (G := fun ξ => Dk ξ ^ 2)
    (A := 4) (B := π ^ 2 / 4) (by norm_num) (by positivity)
    (fun t => (continuous_Dk.pow 2).measurable) (fun ξ _ => tendsto_const_nhds)
    (fun t ht ξ hξ => by
      refine ⟨sq_nonneg _, Kpz.LaxChain.Dk_sq_le_four ξ, ?_⟩
      have h1 : Dk ξ ^ 2 ≤ ξ ^ 2 := Dk_sq_le ξ
      have h2 := pow_le_pow_left₀ (by positivity) (mul_Dk_div_ge ht hξ) 2
      have h3 : (2 / π * |ξ|) ^ 2 = 4 / π ^ 2 * ξ ^ 2 := by rw [mul_pow, sq_abs]; ring
      rw [h3] at h2
      have h4 : π ^ 2 / 4 * (4 / π ^ 2 * ξ ^ 2) = ξ ^ 2 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ π ^ 2 / 4)])
  -- along the integers the windowed integral is `2π`
  have hnI : ∀ n : ℕ, 0 < n → ∫ ξ in Ioc (-(π * n)) (π * n), Dk ξ ^ 2 / (n * Dk (ξ / n)) ^ 2 =
      2 * π := by
    intro n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h0 := (fejerQ_coeff n 0).2
    simp only [Int.cast_zero, zero_mul, cos_zero, one_mul, abs_zero, sub_zero] at h0
    rw [max_eq_left hn'.le, integral_brillouin_scale _ hn'] at h0
    have e : ∀ ξ, fejerQ n (ξ / n) / n = n * (Dk ξ ^ 2 / (n * Dk (ξ / n)) ^ 2) := by
      intro ξ
      rw [fejerQ_eq_Dk, mul_div_cancel₀ _ hn'.ne']
      rcases eq_or_ne (Dk (ξ / n)) 0 with hz | hz
      · simp [hz]
      · field_simp
    simp_rw [e] at h0
    rw [integral_const_mul] at h0
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    set I := ∫ ξ in Ioc (-(π * n)) (π * n), Dk ξ ^ 2 / (n * Dk (ξ / n)) ^ 2
    have h3 : (n : ℝ) * ((2 * π)⁻¹ * I) = n * 1 := by
      rw [mul_one, mul_left_comm]; exact h0
    have h4 := mul_left_cancel₀ hn'.ne' h3
    rw [inv_mul_eq_iff_eq_mul₀ h2pi.ne', mul_one] at h4
    exact h4
  have hlim := h.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => ∫ ξ in Ioc (-(π * n)) (π * n),
      Dk ξ ^ 2 / (n * Dk (ξ / n)) ^ 2) atTop (𝓝 (2 * π)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hnI n hn).symm
  have heq := tendsto_nhds_unique hlim hconst
  have e2 : ∀ ξ, Dk ξ ^ 2 / ξ ^ 2 = 2 * ker ξ := by
    intro ξ; rw [Dk_sq, ker]; ring
  simp_rw [e2, integral_const_mul] at heq
  linarith

/-- `∫_ℝ (2 - 2cos ωξ)/ξ² dξ = 2π|ω|`. -/
theorem integral_two_sub_two_cos_div_sq (ω : ℝ) :
    ∫ ξ, (2 - 2 * cos (ω * ξ)) / ξ ^ 2 = 2 * π * |ω| := by
  have e : ∀ ξ, (2 - 2 * cos (ω * ξ)) / ξ ^ 2 = 2 * (|ω| ^ 2 * ker (|ω| * ξ)) := by
    intro ξ
    rw [← ker_scale ω ξ, mul_comm ξ ω]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left (fun y => ker y),
    integral_ker_eq]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  have hω' : 0 < |ω| := abs_pos.2 hω
  rw [abs_inv, abs_abs, smul_eq_mul]
  field_simp

lemma integrable_two_sub_two_cos_div_sq (ω : ℝ) :
    Integrable fun ξ : ℝ => (2 - 2 * cos (ω * ξ)) / ξ ^ 2 := by
  have e : (fun ξ : ℝ => (2 - 2 * cos (ω * ξ)) / ξ ^ 2) =
      fun ξ => 2 * (|ω| ^ 2 * ker (|ω| * ξ)) := by
    funext ξ
    rw [← ker_scale ω ξ, mul_comm ξ ω]; ring
  rw [e]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  exact ((integrable_ker.comp_mul_left' (abs_ne_zero.2 hω)).const_mul _).const_mul _

end Kpz.Singlet
