import Kpz.Transport.ClippedCurrent

/-! The constant-level lower bound for the average of the second spatial moment. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kpz.Transport

open Kpz.ZeroMomentum

lemma cosine_quadratic_lower {y : ℝ} (hy : |y| ≤ 1) :
    11 / 12 * y ^ 2 ≤ 2 * (1 - Real.cos y) := by
  let u := |y| / 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1 / 2 := by dsimp [u]; linarith
  have hs : (23 / 24 : ℝ) * u ≤ sin u := by
    rcases hu.eq_or_lt with z | p
    · rw [← z]; simp
    have h := Real.sin_gt_sub_cube p
    have hab : 0 ≤ u * (1/2-u) * (1/2+u) := by positivity
    nlinarith
  have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ (23 / 24 : ℝ) * u) hs 2
  have hid := Real.sin_sq_eq_half_sub u
  rw [show 2*u = |y| by dsimp [u]; ring, Real.cos_abs] at hid
  have hsq : 4*u^2 = y^2 := by dsimp [u]; rw [div_pow, sq_abs]; ring
  nlinarith [sq_nonneg u]

private def rate (t ω : ℝ) := kernT t ω / t ^ 2

private lemma rate_nonneg (t ω : ℝ) : 0 ≤ rate t ω :=
  div_nonneg (kernT_nonneg _ _) (sq_nonneg _)

private lemma rate_le_one (t ω : ℝ) : rate t ω ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht, rate]
  · exact (div_le_one (sq_pos_of_ne_zero ht)).2 (kernT_le _ _)

private lemma rate_measurable : Measurable (fun p : ℝ × ℝ => rate p.1 p.2) := by
  unfold rate kernT
  apply Measurable.div (g := fun p : ℝ × ℝ => p.1 ^ 2) _ (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (by fun_prop) (by fun_prop)

private lemma rate_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (ω : ℝ) :
    Integrable (fun t => rate t ω) μ :=
  (integrable_const 1).mono' (rate_measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg t ω)]
                              using rate_le_one t ω)

private lemma rate_lower {t ω : ℝ} (ht : 0 < t) (hw : |ω*t| ≤ 1) : 11/12 ≤ rate t ω := by
  unfold rate
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  unfold kernT
  split_ifs with h0
  · nlinarith [sq_nonneg t]
  · rw [le_div_iff₀ (sq_pos_of_ne_zero h0)]
    nlinarith [cosine_quadratic_lower hw]

private lemma clipped_time {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    11 / 12 * clippedInv T⁻¹ ω ≤ ∫ t in Ioc 0 T, rate t ω := by
  let m := clippedInv T⁻¹ ω
  have hm : 0 ≤ m := clippedInv_nonneg _ _
  have hmT : m ≤ T := by simpa only [inv_inv] using clippedInv_le (inv_pos.mpr hT) ω
  have hp : 0 < max T⁻¹ |ω| := (inv_pos.mpr hT).trans_le (le_max_left _ _)
  have hwm : |ω| * m ≤ 1 := by
    change |ω| * (max T⁻¹ |ω|)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one hp]
    exact le_max_right _ _
  have he : ∫ _ : ℝ in Ioc 0 m, (11/12 : ℝ) = 11/12 * m := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hm, mul_comm]
  rw [← he]
  exact (setIntegral_mono_on (integrableOn_const (by simp)) (rate_integrable _ _) measurableSet_Ioc
    (fun t ht => rate_lower ht.1 (by rw [abs_mul, abs_of_pos ht.1]; exact
      (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg ω)).trans hwm))).trans
    (setIntegral_mono_set (rate_integrable _ _) (ae_of_all _ fun t => rate_nonneg t ω)
      (ae_of_all _ fun _ ht => ⟨ht.1, ht.2.trans hmT⟩))

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compact-time kernel dominates the clipped current inverse frequency. -/
theorem time_average_clipped (X : ChainZero c H) {T : ℝ} (hT : 0 < T) :
    11 / 12 * clippedCurrent (X.I 0) T⁻¹ ≤ ∫ t in Ioc 0 T, X2 X.toChain t / t^2 := by
  let μ := X.I 0
  let ν := volume.restrict (Ioc 0 T)
  letI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [X.I_univ 0]; simp⟩
  have hi : Integrable (Function.uncurry rate) (ν.prod μ) :=
    (integrable_const 1).mono' rate_measurable.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa only [Function.uncurry_apply_pair, Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (rate_nonneg p.1 p.2)]
                                using rate_le_one p.1 p.2)
  have e : (∫ t in Ioc 0 T, X2 X.toChain t / t^2) = ∫ ω, (∫ t in Ioc 0 T, rate t ω) ∂μ := by
    calc _ = ∫ t, ∫ ω, rate t ω ∂μ ∂ν := by
          apply setIntegral_congr_fun measurableSet_Ioc
          intro t ht
          change X2 X.toChain t / t ^ 2 = ∫ ω, kernT t ω / t ^ 2 ∂μ
          rw [integral_div, show X2 X.toChain t = _ from X.X2_formula t ht.1.le]
      _ = _ := integral_integral_swap hi
  rw [e]
  calc _ = ∫ ω, (11 / 12) * clippedInv T⁻¹ ω ∂μ := (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono ((integrable_clippedInv μ (inv_pos.mpr hT)).const_mul _)
      hi.integral_prod_right (clipped_time hT)

/-- kz:thm:const(ii), at every T ≥ 1. -/
theorem time_average_lower (X : ChainZero c H) {T : ℝ} (hT1 : 1 ≤ T) :
    11 / 12 * csharp c.d * T ^ ((1 : ℝ)/3) ≤ ∫ t in Ioc 0 T, X2 X.toChain t / t^2 := by
  have hT : 0 < T := by linarith
  have hs := clippedCurrent_zero X (inv_pos.mpr hT) (inv_le_one_of_one_le₀ hT1)
  rw [Real.inv_rpow hT.le, div_inv_eq_mul] at hs
  exact le_trans (by linarith : _ ≤ 11/12 * clippedCurrent (X.I 0) T⁻¹) (time_average_clipped X hT)

end Kpz.Transport
