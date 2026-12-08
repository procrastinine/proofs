import Kpz.Transport.TimeAverage
import Kpz.ZeroMomentum.Swap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Constant-level growth of the second spatial moment along arbitrarily late times. -/
noncomputable section
open Real MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace Kpz.Transport

open Kpz.ZeroMomentum
variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma X2_rate_range (X : ChainZero c H) {t : ℝ} (ht : 0 < t) :
    0 ≤ X2 X.toChain t / t ^ 2 ∧ X2 X.toChain t / t ^ 2 ≤ 2 := by
  letI : IsFiniteMeasure (X.I 0) := ⟨by rw [X.I_univ 0]; simp⟩
  have he : X2 X.toChain t = ∫ ω, kernT t ω ∂(X.I 0) := X.X2_formula t ht.le
  rw [he]
  constructor
  · exact div_nonneg (integral_nonneg (kernT_nonneg t)) (sq_nonneg _)
  · rw [div_le_iff₀ (sq_pos_of_pos ht)]
    apply (integral_mono_of_nonneg (ae_of_all _ (kernT_nonneg t)) (integrable_const (t^2))
      (ae_of_all _ (kernT_le t))).trans
    simp [Measure.real, X.I_univ]

private lemma time_average_upper (X : ChainZero c H) {R T a : ℝ} (hR : 0 < R) (hRT : R ≤ T)
    (ha : 0 ≤ a) (hbound : ∀ t ≥ R, X2 X.toChain t ≤ a * t ^ ((4 : ℝ)/3)) :
    ∫ t in Ioc 0 T, X2 X.toChain t / t^2 ≤ 2*R + 3*a*T ^ ((1 : ℝ)/3) := by
  have hT := hR.trans_le hRT
  let q : ℝ := -2/3
  let f := (Ioc 0 R).indicator (fun _ : ℝ => (2 : ℝ))
  have hq : -1 < q := by dsimp [q]; norm_num
  have hpow : IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 T) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hq).1
  have hf : IntegrableOn f (Ioc 0 T) volume :=
    (integrable_const _).indicator measurableSet_Ioc
  have hp : ∫ t in Ioc 0 T, t ^ q = 3 * T ^ ((1 : ℝ)/3) := by
    rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hq)]
    norm_num [q, show ((-2:ℝ)/3+1) = 1/3 by norm_num, Real.zero_rpow] <;> ring
  have hv : ∫ t in Ioc 0 T, f t = 2 * R := by
    rw [show f = _ from (rfl : f = (Ioc 0 R).indicator (fun _ : ℝ => (2 : ℝ))),
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hRT),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hR.le, mul_comm]
  calc _ ≤ ∫ t in Ioc 0 T, f t + a*t^q := by
         apply integral_mono_of_nonneg _ (hf.add (hpow.const_mul a)) _
         · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
           exact (X2_rate_range X ht.1).1
         · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
           change X2 X.toChain t / t^2 ≤ f t + a * t^q
           by_cases hr : t ≤ R
           · rw [show f t = 2 from indicator_of_mem (s := Ioc 0 R) ⟨ht.1, hr⟩ _]
             exact (X2_rate_range X ht.1).2.trans (le_add_of_nonneg_right
               (mul_nonneg ha (Real.rpow_nonneg ht.1.le _)))
           · rw [show f t = 0 from indicator_of_notMem (s := Ioc 0 R) (fun h => hr h.2) _, zero_add]
             calc _ ≤ (a * t ^ ((4 : ℝ)/3)) / t^2 :=
                        div_le_div_of_nonneg_right (hbound t (le_of_not_ge hr)) (sq_nonneg _)
               _ = _ := by
                 rw [mul_div_assoc, show q = (4:ℝ)/3 - (2:ℕ) by dsimp [q]; norm_num,
                   Real.rpow_sub ht.1, Real.rpow_natCast]
    _ = _ := by rw [integral_add hf (hpow.const_mul a), hv, integral_const_mul, hp]; ring

theorem second_moment_frequently_of_average (X : ChainZero c H) {a b T₀ : ℝ}
    (lower : ∀ T ≥ T₀, b*T^((1:ℝ)/3) ≤ ∫ t in Ioc 0 T, X2 X.toChain t/t^2) (ha : a < b/3) :
    ∃ᶠ t : ℝ in atTop, a * t ^ ((4:ℝ)/3) ≤ X2 X.toChain t := by
  by_cases ha0 : a ≤ 0
  · apply Filter.Eventually.frequently
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have he : X2 X.toChain t = _ := X.X2_formula t ht.le
    exact (mul_nonpos_of_nonpos_of_nonneg ha0 (Real.rpow_nonneg ht.le _)).trans
      (he ▸ integral_nonneg (kernT_nonneg t))
  by_contra hf
  rw [Filter.not_frequently] at hf
  obtain ⟨n, hn⟩ := eventually_atTop.1 hf
  let R := max (max 1 T₀) n
  have hR : 0 < R := (zero_lt_one.trans_le (le_max_left 1 T₀)).trans_le (le_max_left _ _)
  let δ := b - 3*a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨T, hRT, hbig⟩ := ((eventually_ge_atTop R).and
    ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/3)).eventually_gt_atTop (2*R/δ))).exists
  have hlow := lower T (((le_max_right 1 T₀).trans (le_max_left _ _)).trans hRT)
  have hup := time_average_upper X hR hRT (le_of_not_ge ha0) (fun t ht =>
    (le_of_not_ge (hn t ((le_max_right (max 1 T₀) n).trans ht))))
  have H := hlow.trans hup
  have hbig' := (div_lt_iff₀ hδ).mp hbig
  dsimp only [δ] at hbig'
  linarith

theorem second_moment_frequently (X : ChainZero c H) {a : ℝ} (ha : a < 11/36*csharp c.d) :
    ∃ᶠ t : ℝ in atTop, a * t ^ ((4:ℝ)/3) ≤ X2 X.toChain t :=
  second_moment_frequently_of_average X (fun _ hT => time_average_lower X hT) (by linarith)

end Kpz.Transport

namespace Kpz.Main

open Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- The weighted time integral has a constant lower bound of order T^(1/3) at every T ≥ 1. -/
theorem second_moment_time_average (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {T : ℝ} (hT : 1 ≤ T) :
    11 / 12 * csharp d * T ^ ((1:ℝ)/3) ≤
      ∫ t in Ioc 0 T, (∑' x : ℤ, (x:ℝ)^2 * ct q t x) / t^2 := by
  obtain ⟨c, hc, hw⟩ := exists_concrete_chainZero hd
  obtain ⟨X, _, _, hx⟩ := hw q hqH hq0 hq
  simpa only [hc, X2, hx] using time_average_lower X hT

/-- For every coefficient below the explicit positive threshold there are arbitrarily late
times when the second moment exceeds that coefficient times t^(4/3). -/
theorem second_moment_constant_level (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {a : ℝ} (ha : a < 11/36*csharp d) :
    ∃ᶠ t : ℝ in atTop, a * t ^ ((4:ℝ)/3) ≤ ∑' x : ℤ, (x:ℝ)^2 * ct q t x := by
  obtain ⟨c, hc, hw⟩ := exists_concrete_chainZero hd
  obtain ⟨X, _, _, hx⟩ := hw q hqH hq0 hq
  simpa only [X2, hx] using second_moment_frequently X (hc ▸ ha)

end Kpz.Main
