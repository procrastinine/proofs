module

public import Kpz.Profile.WaveContourSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Analytic versions of row multipliers on disks

Absolute convergence of the series of L² norms implies almost sure
absolute convergence of the scalar series. A smaller disk thus has
versions which are analytic both in L² and pointwise, away from a
single null set.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {v : ℝ → Lp ℂ 2 μ}

structure AnalyticVersion (v : ℝ → Lp ℂ 2 μ) (U : Set ℂ) where
  value : ℂ → Lp ℂ 2 μ
  path : ℂ × X → ℂ
  analytic : AnalyticOnNhd ℂ value U
  real : ∀ t : ℝ, (t : ℂ) ∈ U → value t = v t
  measurable : Measurable path
  version : ∀ z ∈ U, ⇑(value z) =ᵐ[μ] fun x => path (z,x)
  analytic_path : ∀ᵐ x ∂μ, AnalyticOnNhd ℂ (fun z => path (z,x)) U

namespace StripKernel

variable {c r R : ℝ}

lemma series_term_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℕ → E) (n : ℕ) (z : ℂ) (hz : z ∈ ball (c : ℂ) r) :
    ‖(z-c)^n • a n‖ ≤ r^n * ‖a n‖ := by
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (mem_ball_iff_norm.mp hz).le _) (norm_nonneg _)

lemma series_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℝ) (a : ℕ → E) (h : Summable fun n => r^n * ‖a n‖) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, (z-c)^n • a n) (ball (c : ℂ) r) :=
  (differentiableOn_tsum_of_summable_norm h
    (F := fun n z => (z-c)^n • a n) (fun _ => by fun_prop) isOpen_ball
    (series_term_le a)).analyticOnNhd isOpen_ball

lemma series_norm (a : ℕ → Lp ℂ 2 μ) (hr : 0 < r) (hrR : r < R)
    {B : ℝ} (hb : ∀ n : ℕ, ‖a n‖ ≤ B * R⁻¹^n) :
    Summable fun n => r^n * ‖a n‖ := by
  have hR := hr.trans hrR
  have hs := (summable_geometric_of_lt_one (div_nonneg hr.le hR.le)
    ((div_lt_one hR).mpr hrR)).mul_left B
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  calc
    _ ≤ r^n * (B * R⁻¹^n) := mul_le_mul_of_nonneg_left (hb n) (by positivity)
    _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring

lemma series_norm_ae (a : ℕ → Lp ℂ 2 μ) (hr : 0 < r)
    (hs : Summable fun n => r^n * ‖a n‖) :
    ∀ᵐ x ∂μ, Summable fun n => r^n * ‖a n x‖ := by
  let f : ℕ → Lp ℂ 2 μ := fun n => r^n • a n
  have hf : ∑' n, ‖f n‖ₑ ≠ ∞ := by
    apply tsum_eNorm_ne_top_iff_summable_norm.mpr
    simpa only [f,norm_smul,norm_pow,Real.norm_of_nonneg hr.le] using hs
  have h : ∀ᵐ x ∂μ, Summable fun n => ‖f n x‖ := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2)
    simpa only [Lp.eNorm_def] using hf
  filter_upwards [h,ae_all_iff.mpr fun n => Lp.coeFn_smul (r^n) (a n)] with x hx he
  exact hx.congr fun n => by
    rw [show f n x = _ from he n,Pi.smul_apply,norm_smul,norm_pow,Real.norm_of_nonneg hr.le]

lemma series_ae (a : ℕ → Lp ℂ 2 μ) (hs : Summable fun n => r^n * ‖a n‖)
    (z : ℂ) (hz : z ∈ ball (c : ℂ) r) :
    ⇑(∑' n, (z-c)^n • a n) =ᵐ[μ] fun x => ∑' n, (z-c)^n • a n x := by
  have h := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => series_term_le a n z hz)
  refine (Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr h)).trans ?_
  filter_upwards [ae_all_iff.mpr fun n => Lp.coeFn_smul ((z-c)^n) (a n)] with x hx
  exact tsum_congr fun n => hx n

theorem chart_of_coefficients
    (h : ∀ c R : ℝ, 0 < R → R < 1/2 →
      ∃ (a : ℕ → Lp ℂ 2 μ) (B : ℝ), 0 ≤ B ∧ (∀ n : ℕ, ‖a n‖ ≤ B * R⁻¹^n) ∧
        ∀ t ∈ ball c R, HasSum (fun n : ℕ => (t-c)^n • a n) (v t))
    (c : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    Nonempty (AnalyticVersion v (ball (c : ℂ) r)) := by
  obtain ⟨R,hR,hR'⟩ := exists_between hr'
  obtain ⟨a,B,_,hb,ha⟩ := h c R (hr.trans hR) hR'
  have hs := series_norm a hr hR hb
  refine ⟨⟨_,fun p => ∑' n, (p.1-c)^n • a n p.2,series_analytic c a hs,
    fun t ht => ?_,?_,series_ae a hs,?_⟩⟩
  · rw [mem_ball_iff_norm,← ofReal_sub,norm_real] at ht
    have he := (ha t (mem_ball_iff_norm.mpr (ht.trans hR))).tsum_eq
    simp only [← ofReal_sub,← ofReal_pow,Complex.coe_smul]
    exact he
  · exact Measurable.tsum fun n =>
      (((measurable_fst.sub measurable_const).pow_const n).smul
        ((Lp.stronglyMeasurable (a n)).measurable.comp measurable_snd))
  · filter_upwards [series_norm_ae a hr hs] with x hx
    exact series_analytic c (fun n => a n x) hx

theorem chart {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {g : ℝ → H} (A : StripKernel (fun u t => ⟪g u,g t⟫_ℂ))
    (L : H →L[ℂ] Lp ℂ 2 μ) (c : ℝ) (hr : 0 < r) (hr' : r < 1/2) :
    Nonempty (AnalyticVersion (fun t => L (g t)) (ball (c : ℂ) r)) := by
  refine chart_of_coefficients (fun d R hR hR' => ?_) c hr hr'
  obtain ⟨a,B,hB,hb,ha⟩ := A.coefficients d hR hR'
  refine ⟨fun n => L (a n), ‖L‖ * B, by positivity,fun n => ?_,fun t ht => ?_⟩
  · rw [mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
  · have h := (L.restrictScalars ℝ).hasSum (ha t ht)
    simp only [map_smul] at h
    exact h

end StripKernel
end Kpz.Profile.Cut
