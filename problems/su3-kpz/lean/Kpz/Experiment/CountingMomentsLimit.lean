import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic

/-! Passing polynomial moments through weak limits of the finite transfer laws. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
namespace Kpz.Experiment

private def upperCut {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x) (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min (f x) (n : ℝ))
    (hf.min continuous_const) n (fun x => by
      rw [Real.norm_of_nonneg (le_min (hpos x) (Nat.cast_nonneg n))]
      exact min_le_right _ _)

private def signedCut {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) (hR : 0 ≤ R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-R) (min (f x) R))
    (continuous_const.max (hf.min continuous_const)) R (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)

variable {ν : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}

/-- An upper bound on expectations of a nonnegative continuous observable passes to a weak limit,
including finiteness of its Lebesgue integral. -/
theorem weak_limit_moment_bound (hw : Tendsto ν atTop (𝓝 μ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 ≤ f x) (hi : ∀ n, Integrable f (ν n : Measure ℝ)) {C : ℝ}
    (hb : ∀ n, ∫ x, f x ∂(ν n : Measure ℝ) ≤ C) :
    Integrable f (μ : Measure ℝ) ∧ ∫ x, f x ∂(μ : Measure ℝ) ≤ C := by
  let g := upperCut hf hpos
  have hg (k : ℕ) : ∫ x, g k x ∂(μ : Measure ℝ) ≤ C := by
    apply le_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw (g k))
    intro n
    exact (integral_mono ((g k).integrable _) (hi n) (fun x => min_le_left _ _)).trans (hb n)
  have hp (k : ℕ) (x : ℝ) : 0 ≤ g k x := le_min (hpos x) (Nat.cast_nonneg k)
  have hl : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x) ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => ((g n).integrable _).aemeasurable.ennreal_ofReal
    · apply ae_of_all; intro x i j hij
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))
    · apply ae_of_all; intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (f x)] with k hk
      change ENNReal.ofReal (f x) = ENNReal.ofReal (min (f x) (k:ℝ))
      rw [min_eq_left hk]
  have hL : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto' hl; intro k
    rw [← ofReal_integral_eq_lintegral_ofReal ((g k).integrable _) (ae_of_all _ (hp k))]
    exact ENNReal.ofReal_le_ofReal (hg k)
  have hnn : 0 ≤ᵐ[(μ : Measure ℝ)] f := ae_of_all _ hpos
  have hfi : Integrable f (μ : Measure ℝ) :=
    ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
      (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn] at hL
  have hC := (integral_nonneg hpos : 0 ≤ ∫ x, f x ∂(ν 0 : Measure ℝ)).trans (hb 0)
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hL

private lemma integrable_of_square {μ : ProbabilityMeasure ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hi : Integrable (fun x => f x ^ 2) (μ : Measure ℝ)) : Integrable f (μ : Measure ℝ) := by
  apply ((integrable_const (μ := (μ : Measure ℝ)) (1:ℝ)).add hi).mono' hf.aestronglyMeasurable
  apply ae_of_all; intro x
  change ‖f x‖ ≤ 1 + (f x)^2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f x|-1),sq_abs (f x), abs_nonneg (f x)]

private lemma cut_error {μ : ProbabilityMeasure ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hi : Integrable (fun x => f x ^ 2) (μ : Measure ℝ)) {C R : ℝ} (hR : 0 < R)
    (hb : ∫ x, f x ^ 2 ∂(μ : Measure ℝ) ≤ C) :
    |(∫ x, f x ∂(μ : Measure ℝ)) - ∫ x, signedCut hf R hR.le x ∂(μ : Measure ℝ)| ≤ C/R := by
  let g := signedCut hf R hR.le
  rw [← integral_sub (integrable_of_square hf hi) (g.integrable _)]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, f x ^ 2 / R ∂(μ : Measure ℝ) := by
      apply integral_mono ((integrable_of_square hf hi).sub (g.integrable _)).abs (hi.div_const R)
      intro x
      change |f x - max (-R) (min (f x) R)| ≤ (f x)^2 / R
      rw [le_div_iff₀ hR]
      rcases le_total (f x) (-R) with h | h
      · rw [min_eq_left (by linarith), max_eq_left h, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (f x + R), sq_nonneg R, mul_nonpos_of_nonpos_of_nonneg (show f x ≤ 0 by linarith) hR.le]
      · rcases le_total (f x) R with h' | h'
        · rw [min_eq_left h', max_eq_right h, sub_self, abs_zero, zero_mul]
          positivity
        · rw [min_eq_right h', max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h'), mul_nonneg hR.le (sub_nonneg.mpr h')]
    _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hb hR.le

/-- A uniform second moment of a continuous real observable implies convergence of its expectation
under weak convergence of probabilities. -/
theorem weak_integral_of_square (hw : Tendsto ν atTop (𝓝 μ)) {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ n, Integrable (fun x => f x ^ 2) (ν n : Measure ℝ)) {C : ℝ}
    (hb : ∀ n, ∫ x, f x ^ 2 ∂(ν n : Measure ℝ) ≤ C) :
    Integrable f (μ : Measure ℝ) ∧
      Tendsto (fun n => ∫ x, f x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  obtain ⟨hμ,hbound⟩ := weak_limit_moment_bound hw (hf.pow 2) (fun x => sq_nonneg _) hi hb
  refine ⟨integrable_of_square hf hμ, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hC := (integral_nonneg (fun x => sq_nonneg (f x)) : 0 ≤ ∫ x, f x^2 ∂(ν 0 : Measure ℝ)).trans (hb 0)
  let R := (C+1)*4/ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : C/R < ε/4 := by
    rw [div_lt_iff₀ hR]; dsimp [R]; field_simp; linarith
  let g := signedCut hf R hR.le
  have hc := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g
  filter_upwards [(Metric.tendsto_nhds.mp hc) (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hn' := cut_error hf (hi n) hR (hb n)
  have hm' := cut_error hf hμ hR hbound
  change |(∫ x, f x ∂(ν n : Measure ℝ)) - ∫ x, g x ∂(ν n : Measure ℝ)| ≤ _ at hn'
  change |(∫ x, f x ∂(μ : Measure ℝ)) - ∫ x, g x ∂(μ : Measure ℝ)| ≤ _ at hm'
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn'
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm'
  obtain ⟨hc₁,hc₂⟩ := abs_lt.mp hn
  apply abs_lt.mpr; constructor <;> linarith

end Kpz.Experiment
