import Kpz.Transport.TimeAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Transport from rows whose current grows with the size of the register

Suppose that for every `s` in some range a measure `μ` satisfies

  `a s ≤ C s² μ([-v,v])^{1/2} + ∫_{|ω|≥v} dμ/|ω|`  for every `v > 0`.

* `clipped_of_growing`: `ε s ≤ ∫ dμ/max(v,|ω|)` when `v s³ ≤ 1`, with `ε > 0` depending only on `a` and `C`.
* `frequently_of_average`: if `∫_0^T X(t) t⁻² dt ≥ c T^{1/3}` for large `T`, then `X(t) ≥ c' t^{4/3}` for
  arbitrarily large `t`.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Kpz.ZeroMomentum

open Kpz.Transport

/-- The clipped inverse frequency from one row. -/
theorem clipped_of_growing {a C : ℝ} (ha : 0 < a) (hC : 0 < C) : ∃ ε > 0, ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℕ)
    (v : ℝ), 0 < v → v * (s : ℝ) ^ 3 ≤ 1 →
    a * s ≤ C * (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal) + ∫ ω in {ω : ℝ | v ≤ |ω|}, |ω|⁻¹ ∂μ →
    ε * s ≤ clippedCurrent μ v := by
  refine ⟨min (a / 3) ((a / (3 * C)) ^ 2), by positivity, fun μ _ s v hv hs h => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (a / 3) ((a / (3 * C)) ^ 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  rw [← hε]
  by_contra hcon
  push Not at hcon
  have hs0 : 0 < (s : ℝ) := by
    rcases Nat.eq_zero_or_pos s with rfl | h1
    · have : 0 ≤ clippedCurrent μ v := integral_nonneg (clippedInv_nonneg v)
      simp at hcon; linarith
    · exact_mod_cast h1
  have h1 : (μ (Icc (-v) v)).toReal ≤ v * (ε * s) := by
    have := (mass_div_le_clippedCurrent μ hv).trans hcon.le
    rwa [div_le_iff₀ hv, mul_comm] at this
  have h2 := (tail_le_clippedCurrent μ hv).trans hcon.le
  have h3 : (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal) ≤ s * Real.sqrt ε := by
    calc (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal) ≤ (s : ℝ) ^ 2 * Real.sqrt (v * (ε * s)) := by gcongr
      _ = s * Real.sqrt (v * (s : ℝ) ^ 3 * ε) := by
        rw [show v * (s : ℝ) ^ 3 * ε = (s : ℝ) ^ 2 * (v * (ε * s)) by ring,
          Real.sqrt_mul (sq_nonneg (s : ℝ)) (v * (ε * s)), Real.sqrt_sq hs0.le]
        ring
      _ ≤ s * Real.sqrt (1 * ε) := by gcongr
      _ = _ := by rw [one_mul]
  have h4 : Real.sqrt ε ≤ a / (3 * C) := by
    rw [← Real.sqrt_sq (show 0 ≤ a / (3 * C) by positivity)]
    exact Real.sqrt_le_sqrt (hε.le.trans (min_le_right _ _))
  have h5 : ε ≤ a / 3 := hε.le.trans (min_le_left _ _)
  have h6 : C * (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal) ≤ a / 3 * s := by
    calc C * (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal) =
        C * ((s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-v) v)).toReal)) := by ring
      _ ≤ C * (s * (a / (3 * C))) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hs0.le)) hC.le
      _ = _ := by field_simp
  have h7 : ε * s ≤ a / 3 * s := mul_le_mul_of_nonneg_right h5 hs0.le
  nlinarith [mul_pos ha hs0]

/-- The size of the register for given `v` and `D`. -/
lemma exists_size {κ : ℝ} (hκ : 0 < κ) (N : ℕ) : ∃ δ > 0, ∀ v D : ℝ, 0 < v → v ≤ δ → 0 ≤ D → D ≤ δ →
    ∃ s : ℕ, N ≤ s ∧ v * (s : ℝ) ^ 3 ≤ κ ^ 3 ∧ (s : ℝ) ^ 2 * D ≤ κ ^ 2 ∧
      κ / 2 / max (v ^ ((1 : ℝ) / 3)) (Real.sqrt D) ≤ s := by
  obtain ⟨r, hr⟩ : ∃ r, r = κ / (N + 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  refine ⟨min (r ^ 3) (r ^ 2), by positivity, fun v D hv hv1 hD hD1 => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = max (v ^ ((1 : ℝ) / 3)) (Real.sqrt D) := ⟨_, rfl⟩
  have hv3 : (v ^ ((1 : ℝ) / 3)) ^ 3 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
  have hv0 : 0 < v ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hv _
  have hm0 : 0 < m := by rw [hm]; exact lt_max_of_lt_left hv0
  have hmr : m ≤ r := by
    rw [hm]
    refine max_le ?_ ?_
    · exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hr0.le (by rw [hv3]; exact hv1.trans (min_le_left _ _))
    · rw [← Real.sqrt_sq hr0.le]; exact Real.sqrt_le_sqrt (hD1.trans (min_le_right _ _))
  have hx : (N + 1 : ℝ) ≤ κ / m := by
    rw [le_div_iff₀ hm0]
    calc (N + 1 : ℝ) * m ≤ (N + 1) * r := by gcongr
      _ = κ := by rw [hr]; field_simp
  have hx0 : 0 ≤ κ / m := by positivity
  have hs1 := Nat.floor_le hx0
  have hs2 := Nat.lt_floor_add_one (κ / m)
  have hsm : (⌊κ / m⌋₊ : ℝ) * m ≤ κ := by rwa [← le_div_iff₀ hm0]
  refine ⟨⌊κ / m⌋₊, Nat.le_floor (by linarith), ?_, ?_, ?_⟩
  · calc v * (⌊κ / m⌋₊ : ℝ) ^ 3 = ((⌊κ / m⌋₊ : ℝ) * v ^ ((1 : ℝ) / 3)) ^ 3 := by rw [mul_pow, hv3]; ring
      _ ≤ ((⌊κ / m⌋₊ : ℝ) * m) ^ 3 := by gcongr; rw [hm]; exact le_max_left _ _
      _ ≤ κ ^ 3 := by gcongr
  · calc (⌊κ / m⌋₊ : ℝ) ^ 2 * D = ((⌊κ / m⌋₊ : ℝ) * Real.sqrt D) ^ 2 := by rw [mul_pow, Real.sq_sqrt hD]
      _ ≤ ((⌊κ / m⌋₊ : ℝ) * m) ^ 2 := by gcongr; rw [hm]; exact le_max_right _ _
      _ ≤ κ ^ 2 := by gcongr
  · rw [← hm, div_right_comm]
    have h1 : 1 ≤ ⌊κ / m⌋₊ := Nat.le_floor (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      push_cast; linarith)
    have h2 : (1 : ℝ) ≤ ⌊κ / m⌋₊ := by exact_mod_cast h1
    linarith

/-- Lower bounds for the time average give large values at arbitrarily late times. -/
theorem frequently_of_average {X : ℝ → ℝ} {M c : ℝ} (hc : 0 < c) (hX : ∀ t, X t ≤ M * t ^ 2) (hX0 : ∀ t, 0 ≤ X t)
    (h : ∀ᶠ T in atTop, c * T ^ ((1 : ℝ) / 3) ≤ ∫ t in Ioc 0 T, X t / t ^ 2) :
    ∃ᶠ t in atTop, c / 6 * t ^ ((4 : ℝ) / 3) ≤ X t := by
  rw [frequently_atTop]
  intro T₀
  by_contra hcon
  push Not at hcon
  have hM : 0 ≤ M := by have := (hX0 1).trans (hX 1); linarith
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = max T₀ 1 := ⟨_, rfl⟩
  have hT₁0 : 1 ≤ T₁ := by rw [hT₁]; exact le_max_right _ _
  have hmain : ∀ T, T₁ ≤ T → ∫ t in Ioc 0 T, X t / t ^ 2 ≤ M * T₁ + c / 2 * T ^ ((1 : ℝ) / 3) := fun T hT => by
    have hT0 : 0 ≤ T := by linarith
    let f : ℝ → ℝ := (Ioc 0 T₁).indicator fun _ => M
    let g : ℝ → ℝ := fun t => c / 6 * t ^ (-(2 : ℝ) / 3)
    have hpow : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) (Ioc 0 T) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := -(2 : ℝ) / 3) (by norm_num)).1
    have hf : IntegrableOn f (Ioc 0 T) volume := (integrable_const _).indicator measurableSet_Ioc
    have hg : IntegrableOn g (Ioc 0 T) volume := hpow.const_mul _
    have e1 : ∫ t in Ioc 0 T, f t = M * T₁ := by
      rw [show f = (Ioc 0 T₁).indicator (fun _ => M) from rfl, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 (Ioc_subset_Ioc_right hT), setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      ring
    have e2 : ∫ t in Ioc 0 T, g t = c / 2 * T ^ ((1 : ℝ) / 3) := by
      rw [show g = fun t => c / 6 * t ^ (-(2 : ℝ) / 3) from rfl, integral_const_mul,
        ← intervalIntegral.integral_of_le hT0, integral_rpow (Or.inl (by norm_num)),
        show -(2 : ℝ) / 3 + 1 = 1 / 3 by norm_num, Real.zero_rpow (by norm_num)]
      ring
    rw [← e1, ← e2, ← integral_add hf hg]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => div_nonneg (hX0 t) (sq_nonneg t)) (hf.add hg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change X t / t ^ 2 ≤ f t + g t
    have ht2 : 0 < t ^ 2 := pow_pos ht.1 2
    have hg0 : 0 ≤ g t := mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
    by_cases h3 : t ≤ T₁
    · rw [show f t = M from indicator_of_mem (s := Ioc 0 T₁) ⟨ht.1, h3⟩ _]
      have := (div_le_iff₀ ht2).2 (hX t)
      linarith
    · rw [show f t = 0 from indicator_of_notMem (s := Ioc 0 T₁) (fun h => h3 h.2) _, zero_add, div_le_iff₀ ht2]
      have h4 := (hcon t ((le_max_left T₀ 1).trans (hT₁ ▸ (not_le.1 h3).le))).le
      refine h4.trans (le_of_eq ?_)
      show _ = c / 6 * t ^ (-(2 : ℝ) / 3) * t ^ 2
      rw [mul_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_add ht.1]
      norm_num
  have hlim : Tendsto (fun T : ℝ => c / 2 * T ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  obtain ⟨T, h1, h2, h3⟩ := (h.and ((eventually_ge_atTop T₁).and (hlim.eventually_gt_atTop (M * T₁)))).exists
  have h4 := h1.trans (hmain T h2)
  linarith

end Kpz.ZeroMomentum
