module

public import Kpz.Profile.WaveUniformFixed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The smoothed Green velocity at the origin

The band estimate in the clock data controls the difference between
the smoothed velocity and the generator. The tail estimate then removes
the momentum cutoff. A majorant suffices throughout, so the result also
applies on an infinite cut measure without integrating either velocity.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d e M : ℝ}

theorem green_velocity_bound (H : Data D d) (hm : 1 ≤ M)
    (he : 0 < e) (he' : e*√M ≤ 1/4) :
    ∃ E : Ω → ℝ, Integrable E D.ν ∧
      (∀ y, min 1 |H.r e 0 y - D.ω y| ≤ E y) ∧
      (∫ y, E y ∂D.ν) ≤ 4/M + e*(6*10^12*d*M*log (2*d/e)^3) := by
  obtain ⟨ht,hm'⟩ := H.outside M hm
  have h := H.bandMean M hm e he he'
  let f := cost D H.w H.r H.s M e 0
  refine ⟨fun y => tail D M y + e*f y, ht.add ((h.integrable 0).const_mul e),?_,?_⟩
  · intro y
    by_cases hy : |D.p 0 y| ≤ M/2
    · have hp : |D.p 0 y| ≤ M := by linarith
      simp only [tail,ite_eq_left hy,zero_add,f,cost,deficit,ite_eq_left hp,H.initial]
      rw [mul_add,mul_div_cancel₀ _ he.ne']
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
    simp only [tail,ite_eq_right hy]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right
      (mul_nonneg he.le (deficit_nonneg M he _ _ _ _ _)))
  rw [integral_add ht ((h.integrable 0).const_mul e),integral_const_mul]
  exact add_le_add hm' (mul_le_mul_of_nonneg_left (h.bound 0) he.le)

private lemma band_vanish (hd : 0 < d) (M : ℝ) :
    Tendsto (fun e => e*(6*10^12*d*M*log (2*d/e)^3)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun e : ℝ => 2*d/e) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < 2*d)
  have h := ((isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero.comp
    ht).const_mul (6*10^12*d*M*(2*d))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  simp only [Function.comp_apply,Real.rpow_one,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

/-- The integral of the truncated velocity error can be made arbitrarily
small. This conclusion does not require a pointwise limit of the clock. -/
theorem green_velocity (H : Data D d) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ E : Ω → ℝ, Integrable E D.ν ∧
      (∀ y, min 1 |H.r e 0 y - D.ω y| ≤ E y) ∧ (∫ y, E y ∂D.ν) < δ := by
  let M := max 1 (8/δ)
  have hm : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hm
  have ht : 4/M ≤ δ/2 := by
    have h := (div_le_iff₀ hδ).mp (show 8/δ ≤ M from le_max_right _ _)
    rw [div_le_iff₀ hM]
    linarith
  have hu : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1/4 / √M :=
    (gt_mem_nhds (by positivity : 0 < 1/4 / √M)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hu,(band_vanish hd M).eventually
    (gt_mem_nhds (half_pos hδ))] with e he he' hv
  obtain ⟨E,hi,hb,hc⟩ := H.green_velocity_bound hm he
    ((lt_div_iff₀ (by positivity : 0 < √M)).mp he').le
  exact ⟨E,hi,hb,hc.trans_lt (by linarith)⟩

end Kpz.Profile.UniformColour.Certificate.Clock.Data
