import Kpz.Profile.Wave
import Kpz.Transport.ChargeIndependence
import Kpz.Transport.MomentumImprovedTime

/-!
# From the quotient to the charge response

Keeping the factor of momentum squared in the lattice error gives a bound on the
whole real axis. In particular the error can be integrated against a fractional
moment kernel even when the order is close to two. At zero momentum a lower
bound along a sequence suffices to determine a lower bound on the coefficient.
-/
noncomputable section
open Real Matrix MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Setting Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q q' : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma tendsto_of_power_rate {f : ℝ → ℝ} {a c C : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ N : ℝ in atTop, |f N - a| ≤ C * N ^ (-c)) : Tendsto f atTop (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hr)
  simpa only [mul_zero] using (tendsto_rpow_neg_atTop hc).const_mul C

lemma scale_cube {t : ℝ} (ht : 0 < t) : (t ^ (1/3:ℝ)) ^ 3 = t := by
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

lemma scale_square {t : ℝ} (ht : 0 < t) : (t ^ (1/3:ℝ)) ^ 2 = t ^ (2/3:ℝ) := by
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

lemma scale_fourth {t : ℝ} (ht : 0 < t) : (t ^ (1/3:ℝ)) ^ 4 = t ^ (4/3:ℝ) := by
  rw [← Real.rpow_mul_natCast ht.le]
  norm_num

lemma scale_rate {t : ℝ} (ht : 0 < t) (c : ℝ) :
    (t ^ (1/3:ℝ)) ^ (-c) = t ^ (-(c/3)) := by
  rw [← Real.rpow_mul ht.le]
  congr 1
  ring

/-- The square of the momentum factor is the square of the momentum up to the fourth order. -/
lemma dispersion_error (k : ℝ) : k^2 - Dk k^2 ≤ k^4 := by
  by_cases hk : |k| ≤ 2
  · have h₁ : |k| - Dk k ≤ |k| ^ 3 / 16 := by linarith only [Dk_ge k hk]
    have h₂ : |k| + Dk k ≤ 2 * |k| := by linarith only [Dk_le_abs k]
    have hD := Dk_nonneg k
    have h := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    have he : |k| ^ 4 = k ^ 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_abs, pow_mul]
    nlinarith only [h, he, sq_abs k, sq_nonneg (k^2)]
  · have hx : 1 ≤ k^2 := by nlinarith [sq_abs k]
    nlinarith [sq_nonneg (Dk k)]

/-- The finite-scale error remains quadratic in momentum, even beyond the zone. -/
lemma wave_discrepancy (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {N : ℝ} (hN : 0 < N) (p : ℝ) :
    |departure q (p / N^2) (N^3) - p^2 * wave q N p| ≤ p^2 * (8 / N^4) := by
  have hw := wave_nonneg q N p
  have hb := wave_tail hd hH h0 htr hN p
  by_cases hz : |p| ≤ π * N^2
  · have he : departure q (p / N^2) (N^3) = N^4 * Dk (p / N^2)^2 * wave q N p := by
      rw [wave, ite_eq_left hz, departure_currentWave hd hH h0 htr hN]
    have ha : N^4 * Dk (p / N^2)^2 ≤ p^2 := by
      apply le_trans (mul_le_mul_of_nonneg_left (Dk_sq_le (p / N^2)) (by positivity))
      field_simp
      exact le_rfl
    have hl : p^2 - N^4 * Dk (p / N^2)^2 ≤ p^4 / N^4 := by
      calc _ = N^4 * ((p / N^2)^2 - Dk (p / N^2)^2) := by field_simp
        _ ≤ N^4 * (p / N^2)^4 := by gcongr; exact dispersion_error _
        _ = _ := by field_simp
    rw [he, ← sub_mul, abs_mul, abs_of_nonneg hw, abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]
    calc _ ≤ p^4 / N^4 * wave q N p := mul_le_mul_of_nonneg_right hl hw
      _ = p^2 / N^4 * (p^2 * wave q N p) := by ring
      _ ≤ p^2 / N^4 * 8 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  · have ha : N^2 ≤ |p| :=
      le_trans (le_mul_of_one_le_left (sq_nonneg N) (by linarith [pi_gt_three])) (not_le.mp hz).le
    have hb' := pow_le_pow_left₀ (sq_nonneg N) ha 2
    rw [sq_abs] at hb'
    have hz' := departure_bounds hd hH h0 htr (p / N^2) (N^3)
    rw [wave, ite_eq_right hz, mul_zero, sub_zero, abs_of_nonneg hz'.1]
    apply hz'.2.trans
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg p]

namespace StrongLimit

theorem uniformly (h : StrongLimit q G) : TendstoUniformly (wave q) G atTop := by
  obtain ⟨c, C, hc, _, hr⟩ := h.rate
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have he : Tendsto (fun N : ℝ => C * N ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hc).const_mul C
  filter_upwards [hr, he.eventually (gt_mem_nhds hε)] with N hN heN p
  rw [Real.dist_eq, abs_sub_comm]
  exact (hN p).trans_lt heN

theorem tendsto (h : StrongLimit q G) (p : ℝ) :
    Tendsto (fun N => wave q N p) atTop (𝓝 (G p)) := h.uniformly.tendsto_at p

theorem unique (h : StrongLimit q G) {H : ℝ → ℝ} (h' : StrongLimit q H) : G = H :=
  funext fun p => tendsto_nhds_unique (h.tendsto p) (h'.tendsto p)

theorem of_charge (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) (hH' : q'ᴴ = q') (h0' : q' ≠ 0) (htr' : trace q' = 0) :
    StrongLimit q' G := by
  have he : wave q = wave q' := by
    funext N p
    rw [wave, wave, currentWave, currentWave,
      (Kpz.Main.spectral_charge_independence hd hH h0 htr hH' h0' htr' _).2]
  exact ⟨h.continuous, by simpa only [← he] using h.rate⟩

theorem nonneg (h : StrongLimit q G) (p : ℝ) : 0 ≤ G p :=
  ge_of_tendsto (h.tendsto p) (.of_forall fun _ => wave_nonneg _ _ _)

theorem even (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) : Function.Even G := by
  intro p
  refine tendsto_nhds_unique ((h.tendsto (-p)).congr' ?_) (h.tendsto p)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact wave_even hd hH h0 htr hN p

theorem response_continuous (h : StrongLimit q G) : Continuous (response G) :=
  continuous_const.sub ((continuous_id.pow 2).mul h.continuous)

theorem response_even (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (htr : trace q = 0) : Function.Even (response G) := by
  intro p
  simp only [response, neg_sq, h.even hd hH h0 htr p]

/-- The time parameter ranges over all positive reals. -/
theorem clockMoment_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      |clockMoment q t / t ^ (4/3:ℝ) - 2 * G 0| ≤ C * t ^ (-c) := by
  obtain ⟨c, C, hc, hC, hr⟩ := h.rate
  refine ⟨c/3, 2*C, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).eventually hr] with t ht hN
  have hx := hN 0
  rw [wave_zero hd hH h0 htr (Real.rpow_pos_of_pos ht (1/3)), scale_cube ht,
    scale_fourth ht, scale_rate ht] at hx
  rw [show clockMoment q t / t ^ (4/3:ℝ) - 2 * G 0 =
    2 * (clockMoment q t / (2 * t ^ (4/3:ℝ)) - G 0) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hx]

theorem clockMoment_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    Tendsto (fun t : ℝ => clockMoment q t / t ^ (4/3:ℝ)) atTop (𝓝 (2 * G 0)) := by
  obtain ⟨_, _, hc, _, hr⟩ := h.clockMoment_rate hd hH h0 htr
  exact tendsto_of_power_rate hc hr

/-- The constant lower bound along a sequence becomes a bound on the limiting coefficient. -/
theorem zero_lower (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) : 11/72 * improvedConstant d ≤ G 0 := by
  by_contra! hl
  obtain ⟨a, ha, ha'⟩ := exists_between
    (show 2 * G 0 < 11/36 * improvedConstant d by linarith only [hl])
  have he := (h.clockMoment_tendsto hd hH h0 htr).eventually (gt_mem_nhds ha)
  obtain ⟨t, ht, ht', ht₀⟩ :=
    ((momentum_improved_time_limsup hd hH h0 htr ha').and_eventually
      (he.and (eventually_gt_atTop (0 : ℝ)))).exists
  exact (not_lt_of_ge ((le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)).mpr ht)) ht'

theorem zero_pos (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) : 0 < G 0 :=
  (mul_pos (by norm_num) (improvedConstant_pos d)).trans_le (h.zero_lower hd hH h0 htr)

/-- The dispersion and quotient errors have a common quadratic factor at every momentum. -/
theorem response_estimate (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) {N C c : ℝ} (hC : 0 < C) (hN : 1 ≤ N)
    (he : ∀ p : ℝ, |wave q N p - G p| ≤ C * N ^ (-c)) (p : ℝ) :
    |chargeCos q (p / N^2) (N^3) - response G p| ≤ p^2 * ((8+C) * N ^ (-(min c 4))) := by
  have hN' := zero_lt_one.trans_le hN
  have hdif := wave_discrepancy hd hH h0 htr hN' p
  have ha := Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left c 4))
  have hb : 8 / N^4 ≤ 8 * N ^ (-(min c 4)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast N 4, ← Real.rpow_neg hN'.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (by simp))) (by norm_num)
  rw [show chargeCos q (p / N^2) (N^3) - response G p =
    p^2 * G p - departure q (p / N^2) (N^3) by unfold response departure chargeCos; ring, abs_sub_comm]
  apply (abs_sub_le _ (p^2 * wave q N p) _).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg p), add_mul, mul_add]
  exact add_le_add (hdif.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg p)))
    (mul_le_mul_of_nonneg_left ((he p).trans (mul_le_mul_of_nonneg_left ha hC.le)) (sq_nonneg p))

theorem response_rate (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
      |chargeCos q (p / N^2) (N^3) - response G p| ≤ p^2 * (C * N ^ (-c)) := by
  obtain ⟨c, C, hc, hC, hr⟩ := h.rate
  refine ⟨min c 4, 8 + C, lt_min hc (by norm_num), by positivity, ?_⟩
  filter_upwards [hr, eventually_ge_atTop (1:ℝ)] with N he hN
  exact response_estimate hd hH h0 htr hC hN he

theorem response_tendsto (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (p : ℝ) :
    Tendsto (fun N : ℝ => chargeCos q (p / N^2) (N^3)) atTop (𝓝 (response G p)) := by
  obtain ⟨c, C, hc, _, hr⟩ := h.response_rate hd hH h0 htr
  apply tendsto_of_power_rate (C := p^2 * C) hc
  filter_upwards [hr] with N hN
  simpa only [mul_assoc] using hN p

theorem response_locally_uniform (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) :
    TendstoLocallyUniformly (fun N p : ℝ => chargeCos q (p / N^2) (N^3))
      (response G) atTop := by
  obtain ⟨c, C, hc, hC, hr⟩ := h.response_rate hd hH h0 htr
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε p => ?_
  have hx : {x : ℝ | x^2 < p^2 + 1} ∈ 𝓝 p :=
    (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simp))
  have he : Tendsto (fun N : ℝ => (p^2 + 1) * (C * N ^ (-c))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop hc).const_mul C).const_mul (p^2 + 1)
  refine ⟨_, hx, ?_⟩
  filter_upwards [hr, he.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℝ)] with N heN hεN hN x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact ((heN x).trans (mul_le_mul_of_nonneg_right (le_of_lt hx) (by positivity))).trans_lt hεN

theorem response_bounds (h : StrongLimit q G) (hd : 2 ≤ d) (hH : qᴴ = q)
    (h0 : q ≠ 0) (htr : trace q = 0) (p : ℝ) : |response G p| ≤ 1 :=
  le_of_tendsto (h.response_tendsto hd hH h0 htr p).abs
    (.of_forall fun _ => chargeCos_bounds hd hH h0 htr _ _)

end StrongLimit
end Kpz.Profile
