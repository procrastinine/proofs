import Kpz.EasyAxis.Data
import Kpz.Transport.BondCurrent
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Current weight and second moment of the easy-axis XXZ chain

For `Δ = cosh η` and `0 < η ≤ 1/4`, with `Λ_0(h) = ∫ min(h⁻¹, |ω|⁻¹) dI_0(ω)` and
`X₂(t) = Σ_x x² c_t(x)`:

* `current_weight`: `Λ_0(h) ≥ min(h^{-1/3}/70, 1/(4η))` for `0 < h ≤ 1`.
* `second_moment_average`: `∫_0^T X₂ t⁻² dt ≥ (11/12) min(T^{1/3}/70, 1/(4η))` for `T ≥ 1`, and
  `second_moment_window`: the integral is at least `(11/840) T^{1/3}` for `1 ≤ T ≤ (17.5/η)³`.
* `second_moment_sup`: for `η ≤ 1/200`, the supremum of `X₂(t)/t` over `1 ≤ t ≤ (17.5/η)³` is at
  least `0.04/(η log(1/η))`.

The proofs use about the current measure `I_0` only the row inequalities, its total mass `8` and the
formula `X₂(t) = ∫ κ_t dI_0`. The bounds are therefore first proved for every measure with these
properties (`clipped_of_rows`, `average_of_rows`, `sup_of_rows`).
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Kpz.EasyAxis

open Kpz.Setting Kpz.Transport Kpz.ZeroMomentum Kpz.Fibre

/-- The row inequalities at zero wavevector, for a measure `μ` in place of `I_0`. -/
def RowInequalities (η : ℝ) (μ : Measure ℝ) : Prop :=
  ∀ (s : ℕ) (θ h : ℝ), 0 < h → rowCurrent η s θ
    ≤ Real.sqrt (rowDefect η s θ) * Real.sqrt ((μ (Icc (-h) h)).toReal)
      + ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ

variable {η : ℝ}

/-- One row: the inverse moment outside `[-h, h]` is at least `s/2` if `4.18 s Ψ^{1/2} ≤ 1`. -/
lemma tail_of_row {μ : Measure ℝ} (hμ : RowInequalities η μ) (hη : 0 < η) (hη' : η ≤ 1 / 4) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : η * (s + 1) ≤ 1) {h : ℝ} (hh : 0 < h)
    (hΨ : 4.18 * s * Real.sqrt ((μ (Icc (-h) h)).toReal) ≤ 1) :
    (s : ℝ) / 2 ≤ ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ := by
  have h1 := hμ s (angle η s) h hh
  have h2 := (rowCurrent_bounds s hη hs hη').1
  have h3 : Real.sqrt (rowDefect η s (angle η s)) ≤ 2.09 * (s : ℝ) ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, rowDefect_upper s hη hs hs1⟩
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ((μ (Icc (-h) h)).toReal))
  have h5 : 2.09 * (s : ℝ) ^ 2 * Real.sqrt ((μ (Icc (-h) h)).toReal) ≤ s / 2 := by
    have := mul_le_mul_of_nonneg_left hΨ (Nat.cast_nonneg (α := ℝ) s)
    nlinarith
  linarith

/-- **The lower bound for the clipped inverse moment, for every measure with the row
inequalities** (proof of xxz:thm:window (i)). -/
theorem clipped_of_rows {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : RowInequalities η μ)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    min (1 / 70 * h ^ (-(1 : ℝ) / 3)) (1 / (4 * η)) ≤ clippedCurrent μ h := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (μ (Icc (-h) h)).toReal := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = clippedCurrent μ h := ⟨_, rfl⟩
  have hψ0 : 0 ≤ ψ := by rw [hψ]; exact ENNReal.toReal_nonneg
  have h1 : ψ ≤ Λ * h := by
    rw [hψ, hΛ, ← div_le_iff₀ hh]; exact mass_div_le_clippedCurrent μ hh
  have h2 : ∫ ω in {ω : ℝ | h ≤ |ω|}, |ω|⁻¹ ∂μ ≤ Λ := by rw [hΛ]; exact tail_le_clippedCurrent μ hh
  -- the largest admissible row
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊1 / η⌋₊ := ⟨_, rfl⟩
  have hinv : 4 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have hn1 : (n : ℝ) ≤ 1 / η := by rw [hn]; exact Nat.floor_le (by positivity)
  have hn2 : 1 / η < n + 1 := by rw [hn]; exact Nat.lt_floor_add_one _
  have hn4 : 4 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast hinv)
  have hadm : ∀ s : ℕ, s + 1 ≤ n → η * (s + 1) ≤ 1 := fun s hs => by
    have h3 : (s : ℝ) + 1 ≤ n := by exact_mod_cast hs
    calc η * ((s : ℝ) + 1) ≤ η * (1 / η) := mul_le_mul_of_nonneg_left (h3.trans hn1) hη.le
      _ = 1 := by field_simp
  rw [← hΛ]
  by_contra hcon
  obtain ⟨hc1, hc2⟩ := lt_min_iff.1 (not_le.1 hcon)
  have hr : ∀ s : ℕ, 1 ≤ s → s + 1 ≤ n → 4.18 * s * Real.sqrt ψ ≤ 1 → (s : ℝ) / 2 ≤ Λ :=
    fun s h3 h4 h5 => (tail_of_row hμ hη hη' h3 (hadm s h4) hh (hψ ▸ h5)).trans h2
  -- the scale of the frequency
  obtain ⟨a, ha⟩ : ∃ a, a = h ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha3 : a ^ 3 = h := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.rpow_le_one hh.le hh1 (by norm_num)
  have hpow : h ^ (-(1 : ℝ) / 3) = a⁻¹ := by
    rw [ha, ← Real.rpow_neg hh.le]; norm_num
  rw [hpow] at hc1
  have h6 : Λ * a < 1 / 70 := by
    have := mul_lt_mul_of_pos_right hc1 ha0
    rwa [mul_assoc, inv_mul_cancel₀ ha0.ne', mul_one] at this
  have h7 : ψ ≤ a ^ 2 / 70 := by
    refine h1.trans ?_
    rw [← ha3]
    nlinarith [sq_nonneg a]
  obtain ⟨r, hr'⟩ : ∃ r, r = Real.sqrt ψ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr']; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ψ := by rw [hr']; exact Real.sq_sqrt hψ0
  have hra : r ≤ 0.12 * a := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hr2]; nlinarith [sq_nonneg a]
  rw [← hr'] at hr
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = n := ⟨n - 1, by omega⟩
  by_cases hA : 4.18 * (m : ℝ) * r ≤ 1
  · have h8 := hr m (by omega) hm.le hA
    have h9 : (m : ℝ) + 1 = n := by exact_mod_cast hm
    have h10 : 1 / (4 * η) = 1 / η / 4 := by field_simp
    rw [h10] at hc2
    linarith
  · have hr1 : 0 < r := by
      refine lt_of_le_of_ne hr0 fun h => hA ?_
      rw [← h]; norm_num
    obtain ⟨x, hx⟩ : ∃ x, x = 1 / (4.18 * r) := ⟨_, rfl⟩
    have hxr : x * (4.18 * r) = 1 := by rw [hx]; field_simp
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; nlinarith
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊x⌋₊ := ⟨_, rfl⟩
    have hj1 : (j : ℝ) ≤ x := by rw [hj]; exact Nat.floor_le (by linarith)
    have hj2 : x < j + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
    have hj3 : 1 ≤ j := by rw [hj]; exact Nat.le_floor (by exact_mod_cast hx1)
    have hj4 : j < m := by
      by_contra hlt
      refine hA ?_
      have : (m : ℝ) ≤ j := by exact_mod_cast not_lt.1 hlt
      calc 4.18 * (m : ℝ) * r = m * (4.18 * r) := by ring
        _ ≤ x * (4.18 * r) := mul_le_mul_of_nonneg_right (this.trans hj1) (by positivity)
        _ = 1 := hxr
    have h8 := hr j hj3 (by omega) (by
      calc 4.18 * (j : ℝ) * r = j * (4.18 * r) := by ring
        _ ≤ x * (4.18 * r) := mul_le_mul_of_nonneg_right hj1 (by positivity)
        _ = 1 := hxr)
    have hj5 : (1 : ℝ) ≤ j := by exact_mod_cast hj3
    -- `x ≤ 2j ≤ 4Λ < 4/(70 a)` and `x ≥ 1/(4.18 · 0.12 a)`
    have h9 : x * a ≤ 4 * (Λ * a) := by nlinarith
    have h10 : 1 ≤ x * a * (4.18 * 0.12) := by
      calc 1 = x * (4.18 * r) := hxr.symm
        _ ≤ x * (4.18 * (0.12 * a)) := by gcongr
        _ = _ := by ring
    linarith

/-! ### Time averages -/

/-- `X(t) = ∫ κ_t dμ`. -/
def kernMoment (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ ω, kernT t ω ∂μ

lemma kernMoment_range {μ : Measure ℝ} [IsFiniteMeasure μ] (hm : μ univ = 8) (t : ℝ) :
    0 ≤ kernMoment μ t ∧ kernMoment μ t ≤ 8 * t ^ 2 := by
  refine ⟨integral_nonneg (kernT_nonneg t), ?_⟩
  refine (integral_mono_of_nonneg (ae_of_all _ (kernT_nonneg t)) (integrable_const (t ^ 2))
    (ae_of_all _ (kernT_le t))).trans (le_of_eq ?_)
  rw [integral_const, Measure.real, hm]
  norm_num

theorem average_of_rows {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : RowInequalities η μ)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {T : ℝ} (hT : 1 ≤ T) :
    11 / 12 * min (1 / 70 * T ^ ((1 : ℝ) / 3)) (1 / (4 * η))
      ≤ ∫ t in Ioc 0 T, kernMoment μ t / t ^ 2 := by
  have hT0 : 0 < T := by linarith
  have h1 := clipped_of_rows hμ hη hη' (inv_pos.2 hT0) (inv_le_one_of_one_le₀ hT)
  rw [Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le, show -(-(1 : ℝ) / 3) = 1 / 3 by norm_num] at h1
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (kernel_average μ hT0)

/-- The end of the time window: `T^{1/3} ≤ 17.5/η` for `T ≤ (17.5/η)³`. -/
lemma rpow_third_le {η T : ℝ} (hη : 0 < η) (hT0 : 0 ≤ T) (hT : T ≤ (17.5 / η) ^ 3) :
    T ^ ((1 : ℝ) / 3) ≤ 17.5 / η := by
  have h1 := Real.rpow_le_rpow hT0 hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rwa [← Real.rpow_natCast (17.5 / η) 3, ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1

theorem window_of_rows {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : RowInequalities η μ)
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {T : ℝ} (hT : 1 ≤ T) (hT' : T ≤ (17.5 / η) ^ 3) :
    11 / 840 * T ^ ((1 : ℝ) / 3) ≤ ∫ t in Ioc 0 T, kernMoment μ t / t ^ 2 := by
  have h1 := average_of_rows hμ hη hη' hT
  have h2 := rpow_third_le hη (by linarith) hT'
  have h3 : 1 / 70 * T ^ ((1 : ℝ) / 3) ≤ 1 / (4 * η) := by
    calc 1 / 70 * T ^ ((1 : ℝ) / 3) ≤ 1 / 70 * (17.5 / η) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = _ := by field_simp; norm_num
  rw [min_eq_left h3] at h1
  linarith

/-- An integral bound: `X ≤ M t²` everywhere and `X ≤ A t` on `[1, T]` give
`∫_0^T X t⁻² ≤ M + A log T`. -/
lemma average_le_log {X : ℝ → ℝ} {M A T : ℝ} (hA : 0 ≤ A) (hT : 1 ≤ T) (h0 : ∀ t, 0 ≤ X t)
    (h1 : ∀ t, X t ≤ M * t ^ 2) (h2 : ∀ t, 1 ≤ t → t ≤ T → X t ≤ A * t) :
    ∫ t in Ioc 0 T, X t / t ^ 2 ≤ M + A * Real.log T := by
  have hM : 0 ≤ M := by have := (h0 1).trans (h1 1); linarith
  let f : ℝ → ℝ := (Ioc 0 1).indicator fun _ => M
  let g : ℝ → ℝ := (Ioc 1 T).indicator fun t => A * t⁻¹
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 T) volume :=
    (intervalIntegral.intervalIntegrable_inv (a := 1) (b := T) (fun t ht h => by
      rw [uIcc_of_le hT] at ht
      have h3 : t = 0 := h
      linarith [ht.1]) continuousOn_id).1
  have hf : IntegrableOn f (Ioc 0 T) volume := (integrable_const _).indicator measurableSet_Ioc
  have hg : IntegrableOn g (Ioc 0 T) volume :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (hinv.const_mul A)).integrableOn
  have e1 : ∫ t in Ioc 0 T, f t = M := by
    rw [show f = (Ioc 0 1).indicator (fun _ => M) from rfl, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_right hT), setIntegral_const]
    simp
  have e2 : ∫ t in Ioc 0 T, g t = A * Real.log T := by
    rw [show g = (Ioc 1 T).indicator (fun t => A * t⁻¹) from rfl,
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc_left zero_le_one), integral_const_mul,
      ← intervalIntegral.integral_of_le hT, integral_inv_of_pos one_pos (by linarith), div_one]
  rw [← e1, ← e2, ← integral_add hf hg]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => div_nonneg (h0 t) (sq_nonneg t))
    (hf.add hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change X t / t ^ 2 ≤ f t + g t
  have ht2 : 0 < t ^ 2 := pow_pos ht.1 2
  by_cases h3 : t ≤ 1
  · rw [show f t = M from indicator_of_mem (s := Ioc 0 1) ⟨ht.1, h3⟩ _,
      show g t = 0 from indicator_of_notMem (s := Ioc 1 T) (fun h => absurd h.1 (not_lt.2 h3)) _,
      add_zero, div_le_iff₀ ht2]
    exact h1 t
  · have h3 := not_le.1 h3
    rw [show f t = 0 from indicator_of_notMem (s := Ioc 0 1) (fun h => absurd h.2 (not_le.2 h3)) _,
      show g t = A * t⁻¹ from indicator_of_mem (s := Ioc 1 T) ⟨h3, ht.2⟩ _, zero_add,
      div_le_iff₀ ht2]
    refine (h2 t h3.le ht.2).trans (le_of_eq ?_)
    field_simp [ht.1.ne']

/-- The numerical step of xxz:cor:sup. -/
lemma sup_constant {A : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 200)
    (h : 11 / 48 / η ≤ 8 + A * (3 * Real.log (17.5 / η))) (hA : 0 ≤ A) :
    0.04 / (η * Real.log (1 / η)) ≤ A := by
  have hinv : 200 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (1 / η) := ⟨_, rfl⟩
  have hL0 : Real.log 200 ≤ L := by rw [hL]; exact Real.log_le_log (by norm_num) hinv
  -- `log 17.5 ≤ 0.55 log 200`
  have h1 : Real.log 17.5 ≤ 0.55 * Real.log 200 := by
    have h2 : (20 : ℝ) * Real.log 17.5 ≤ 11 * Real.log 200 := by
      rw [show (20 : ℝ) * Real.log 17.5 = Real.log (17.5 ^ 20) by rw [Real.log_pow]; norm_num,
        show (11 : ℝ) * Real.log 200 = Real.log (200 ^ 11) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have h2 : Real.log (17.5 / η) ≤ 1.55 * L := by
    rw [show 17.5 / η = 17.5 * (1 / η) by ring, Real.log_mul (by norm_num) (by positivity), ← hL]
    linarith
  have hLpos : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL0
  have h3 : 8 ≤ 0.04 / η := by rw [le_div_iff₀ hη]; linarith
  have h4 : A * (3 * Real.log (17.5 / η)) ≤ A * (3 * (1.55 * L)) :=
    mul_le_mul_of_nonneg_left (by linarith) hA
  rw [← hL, div_le_iff₀ (mul_pos hη hLpos)]
  have h5 : 11 / 48 / η - 0.04 / η ≤ A * (4.65 * L) := by linarith
  have h6 : (11 / 48 - 0.04) ≤ A * (4.65 * L) * η := by
    rw [← sub_div] at h5; exact (div_le_iff₀ hη).1 h5
  have h7 : A * (4.65 * L) * η = 4.65 * (A * (η * L)) := by ring
  rw [h7] at h6
  norm_num at h6 ⊢
  linarith

theorem sup_of_rows {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : RowInequalities η μ)
    (hm : μ univ = 8) (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    BddAbove ((fun t => kernMoment μ t / t) '' Icc 1 ((17.5 / η) ^ 3)) ∧
    0.04 / (η * Real.log (1 / η))
      ≤ sSup ((fun t => kernMoment μ t / t) '' Icc 1 ((17.5 / η) ^ 3)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = (17.5 / η) ^ 3 := ⟨_, rfl⟩
  have hinv : 1 ≤ 17.5 / η := by rw [le_div_iff₀ hη]; linarith
  have hT1 : 1 ≤ T := by rw [hT]; exact one_le_pow₀ hinv
  rw [← hT]
  have hbdd : BddAbove ((fun t => kernMoment μ t / t) '' Icc 1 T) := by
    refine ⟨8 * T, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := by linarith [ht.1]
    simp only
    rw [div_le_iff₀ ht0]
    refine (kernMoment_range hm t).2.trans ?_
    nlinarith [ht.2]
  refine ⟨hbdd, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = sSup ((fun t => kernMoment μ t / t) '' Icc 1 T) := ⟨_, rfl⟩
  have h1 : ∀ t, 1 ≤ t → t ≤ T → kernMoment μ t ≤ A * t := fun t ht ht' => by
    have ht0 : 0 < t := by linarith
    rw [← div_le_iff₀ ht0, hA]
    exact le_csSup hbdd ⟨t, ⟨ht, ht'⟩, rfl⟩
  have hA0 : 0 ≤ A := by
    have := (kernMoment_range hm 1).1.trans (h1 1 le_rfl hT1); linarith
  have h2 := average_le_log hA0 hT1 (fun t => (kernMoment_range hm t).1)
    (fun t => (kernMoment_range hm t).2) h1
  have h3 := average_of_rows hμ hη (by linarith) hT1
  have h4 : T ^ ((1 : ℝ) / 3) = 17.5 / η := by
    rw [hT, ← Real.rpow_natCast (17.5 / η) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
  have h5 : 1 / 70 * (17.5 / η) = 1 / (4 * η) := by field_simp; norm_num
  rw [h4, h5, min_self] at h3
  have h6 : Real.log T = 3 * Real.log (17.5 / η) := by rw [hT, Real.log_pow]; norm_num
  rw [h6] at h2
  rw [← hA]
  refine sup_constant hη hη' (le_trans (le_of_eq ?_) (h3.trans h2)) hA0
  field_simp; norm_num

/-! ### The chain -/

/-- The second moment `X₂(t) = Σ_x x² c_t(x)` of the charge `σ^z/2`. -/
def secondMoment (η t : ℝ) : ℝ := ∑' x : ℤ, (x : ℝ) ^ 2 * (bond η).ct charge t x

lemma current_mass (η : ℝ) (k : ℝ) : (bond η).Ik charge k univ = 8 := by
  rw [(bond η).Ik_univ (bond_conserves η) charge_herm charge_ne_zero, bond_iota]; norm_num

instance (η k : ℝ) : IsFiniteMeasure ((bond η).Ik charge k) :=
  ⟨by rw [current_mass]; exact ENNReal.ofNat_lt_top⟩

theorem chain_rows (hη : 0 < η) : RowInequalities η ((bond η).Ik charge 0) :=
  fun s θ _ hh => row_zero s hη θ hh

theorem secondMoment_eq (η : ℝ) : secondMoment η = kernMoment ((bond η).Ik charge 0) :=
  funext fun t => (bond η).second_moment_eq (bond_conserves η) charge_herm charge_ne_zero
    charge_trace (iota_pos η) t

/-- `0 ≤ X₂(t) ≤ 8t²` (xxz:lem:setting). -/
theorem secondMoment_range (η t : ℝ) : 0 ≤ secondMoment η t ∧ secondMoment η t ≤ 8 * t ^ 2 := by
  rw [secondMoment_eq]; exact kernMoment_range (current_mass η 0) t

/-- **Current weight at low frequency** (xxz:thm:window (i)). -/
theorem current_weight (hη : 0 < η) (hη' : η ≤ 1 / 4) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    min (1 / 70 * h ^ (-(1 : ℝ) / 3)) (1 / (4 * η)) ≤ clippedCurrent ((bond η).Ik charge 0) h :=
  clipped_of_rows (chain_rows hη) hη hη' hh hh1

/-- **The time average of the second moment** (xxz:thm:window (ii)). -/
theorem second_moment_average (hη : 0 < η) (hη' : η ≤ 1 / 4) {T : ℝ} (hT : 1 ≤ T) :
    11 / 12 * min (1 / 70 * T ^ ((1 : ℝ) / 3)) (1 / (4 * η))
      ≤ ∫ t in Ioc 0 T, secondMoment η t / t ^ 2 := by
  rw [secondMoment_eq]; exact average_of_rows (chain_rows hη) hη hη' hT

theorem second_moment_window (hη : 0 < η) (hη' : η ≤ 1 / 4) {T : ℝ} (hT : 1 ≤ T)
    (hT' : T ≤ (17.5 / η) ^ 3) :
    11 / 840 * T ^ ((1 : ℝ) / 3) ≤ ∫ t in Ioc 0 T, secondMoment η t / t ^ 2 := by
  rw [secondMoment_eq]; exact window_of_rows (chain_rows hη) hη hη' hT hT'

/-- **A lower bound for `X₂(t)/t` in a window of times** (xxz:cor:sup). -/
theorem second_moment_sup (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    BddAbove ((fun t => secondMoment η t / t) '' Icc 1 ((17.5 / η) ^ 3)) ∧
    0.04 / (η * Real.log (1 / η))
      ≤ sSup ((fun t => secondMoment η t / t) '' Icc 1 ((17.5 / η) ^ 3)) := by
  rw [secondMoment_eq]; exact sup_of_rows (chain_rows hη) (current_mass η 0) hη hη'

end Kpz.EasyAxis
