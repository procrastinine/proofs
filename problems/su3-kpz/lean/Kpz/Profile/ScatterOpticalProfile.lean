import Kpz.Profile.ScatterOpticalAmplitude

/-!
# A common rate for the spatial profile and its moments

The rate for the normalized wave fixes the powers for every Schwartz
test and every spatial moment through order two. The endpoint uses
the continuous extension at zero momentum. All these rates can be
chosen simultaneously for every nonzero traceless Hermitian charge
in the same dimension.
-/
noncomputable section

open Matrix Real MeasureTheory Filter Set SchwartzMap FourierTransform
open scoped Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.Experiment Kpz.CurrentBound
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma wave_extension (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) {N : ℝ} (hn : 0 < N) :
    Tendsto (fun p : ℝ => (1-chargeCos q (p/N^2) (N^3))/(N^4 * Dk (p/N^2)^2))
      (𝓝[≠] 0) (𝓝 (wave q N 0)) := by
  rw [wave,abs_zero,ite_eq_left (by positivity)]
  refine ((currentWave_continuous hH h0 ht N).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  have hz : ∀ᶠ p : ℝ in 𝓝 0, |p| < π*N^2 :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by simp; positivity))
  filter_upwards [self_mem_nhdsWithin,hz.filter_mono nhdsWithin_le_nhds] with p hp hp'
  have he := wave_eq_div hd hH h0 ht hn (show p ≠ 0 from hp) hp'.le
  rw [wave,ite_eq_left hp'.le] at he
  exact he

namespace StrongLimit

lemma extension (h : StrongLimit q G) :
    Tendsto (fun p : ℝ => (1-response G p)/p^2) (𝓝[≠] 0) (𝓝 (G 0)) := by
  refine ((h.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  change p ≠ 0 at hp
  rw [response,sub_sub_cancel,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp)]

lemma moment_rate_including_endpoint (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) {c C : ℝ} (hC : 0 < C)
    (hr : ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |wave q N p - G p| ≤ C * N^(-c))
    {ℓ : ℝ} (hl : 0 < ℓ) (hl' : ℓ ≤ 2) :
    let A := if ℓ = 2 then 2 * G 0 else momentCoefficient G ℓ
    0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop,
      |(∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) - A| ≤ B*t^(-(ℓ * min c 4 / 6)) := by
  dsimp only
  rcases hl'.eq_or_lt with rfl|hℓ
  · rw [ite_eq_left rfl]
    have hg := h.zero_pos hd hH h0 ht
    refine ⟨by positivity,2*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ),
      (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).eventually hr] with t ht' hN
    have hp := zero_lt_one.trans_le ht'
    have hx := hN 0
    rw [wave_zero hd hH h0 ht (Real.rpow_pos_of_pos hp (1/3)), scale_cube hp,
      scale_fourth hp,scale_rate hp] at hx
    simp only [Real.rpow_two,sq_abs,show (2:ℝ)*2/3=4/3 by norm_num]
    change |clockMoment q t/t^(4/3:ℝ) - 2*G 0| ≤ _
    rw [show clockMoment q t/t^(4/3:ℝ) - 2*G 0 =
        2*(clockMoment q t/(2*t^(4/3:ℝ))-G 0) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hp' := Real.rpow_le_rpow_of_exponent_le ht'
      (show -(c/3) ≤ -(2*min c 4/6) by linarith [min_le_left c 4])
    linarith only [hx,mul_le_mul_of_nonneg_left hp' hC.le]
  · rw [ite_eq_right hℓ.ne]
    exact ⟨h.momentCoefficient_pos hd hH h0 ht hl hℓ,
      h.moment_rate_of_bound hd hH h0 ht hl hℓ hC hr⟩

end StrongLimit

/-- The same exponent and the same profile work for every charge.
For an order strictly less than two the coefficient is an integral
of the charge response, while at two it is twice the value of the
normalized wave at zero momentum. -/
theorem exchange_profile_rates (hd : 2 ≤ d) :
    ∃ (G : ℝ → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ Continuous G ∧ Function.Even G ∧
      0 < G 0 ∧ Continuous (response G) ∧ Function.Even (response G) ∧
      (∀ p, |response G p| ≤ 1) ∧ response G 0 = 1 ∧
      Tendsto (fun p : ℝ => (1-response G p)/p^2) (𝓝[≠] 0) (𝓝 (G 0)) ∧
      (∀ r A : ℝ, 0 < r → 0 < A →
        let m := (d:ℝ)+1
        let V := r^2+1/4
        (2*r*A/V-(V-1/(2*m))*A^4)/(m*Optical.normalizer) ≤ G 0) ∧
      (4*√2/3-3/8)/(((d:ℝ)+1)*Optical.normalizer) ≤ G 0 ∧
      ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0),
        StrongLimit q G ∧
        (∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |wave q N p - G p| ≤ C * N^(-c)) ∧
        TendstoLocallyUniformly (fun N p : ℝ => chargeCos q (p/N^2) (N^3)) (response G) atTop ∧
        (∀ᶠ t : ℝ in atTop, ∀ φ : 𝓢(ℝ, ℂ),
          ‖(∑' x : ℤ, φ ((x:ℝ)/t^(2/3:ℝ)) * (ct q t x : ℂ)) - testLimit G φ‖ ≤
            ((2*π)^2*(8+C)) * (∫ ξ : ℝ, ‖ξ‖^2 * ‖(𝓕 φ) ξ‖) * t^(-(min c 4/3))) ∧
        (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 2 →
          let A := if ℓ = 2 then 2 * G 0 else momentCoefficient G ℓ
          0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop,
            |(∑' x : ℤ, |(x:ℝ)|^ℓ * ct q t x) / t^(2*ℓ/3) - A| ≤ B*t^(-(ℓ * min c 4 / 6))) ∧
        Tendsto (fun t : ℝ => ProbabilityTheory.variance (fun j : ℝ => j / t^(1/3:ℝ))
          (transferLaw hH h0 ht |t| (abs_nonneg t) : Measure ℝ)) atTop
          (𝓝 (chi q * momentCoefficient G 1)) := by
  obtain ⟨n,T,hT⟩ := Kpz.LaxFamily.exists_isSuBasis d
  have hn := hT.card_eq hd
  let a : Fin n := ⟨0,by nlinarith [Nat.sub_add_cancel (show 1 ≤ d^2 by nlinarith)]⟩
  have h0 : T a ≠ 0 := by
    intro he
    have ha := hT.trace_mul a a
    norm_num [he] at ha
  have hH := hT.herm a
  have ht := hT.trace_eq_zero a
  obtain ⟨G,h,_⟩ := exchange_limit hd hH h0 ht
  obtain ⟨c,C,hc,hC,hr⟩ := h.rate
  refine ⟨G,c,C,hc,hC,h.continuous,h.even hd hH h0 ht,h.zero_pos hd hH h0 ht,
    h.response_continuous,h.response_even hd hH h0 ht,h.response_bounds hd hH h0 ht,
    by simp [response],h.extension,fun _ _ hi hj => h.zero_optimized hd hH h0 ht hi hj,
    h.zero_explicit hd hH h0 ht,?_⟩
  intro q hq hq' hqt
  have hh := h.of_charge hd hH h0 ht hq hq' hqt
  have he : wave (T a) = wave q := by
    funext N p
    rw [wave,wave,currentWave,currentWave,
      (Kpz.Main.spectral_charge_independence hd hH h0 ht hq hq' hqt _).2]
  rw [he] at hr
  exact ⟨hh,hr,hh.response_locally_uniform hd hq hq' hqt,hh.schwartz_rate hd hq hq' hqt hC hr,
    fun _ => hh.moment_rate_including_endpoint hd hq hq' hqt hC hr,
    hh.transfer_variance_tendsto hd hq hq' hqt⟩

end Kpz.Profile
