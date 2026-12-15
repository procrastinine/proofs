module

public import Kpz.Profile.WaveQuarticResponse
public import Kpz.Profile.WaveFrequencyFinitePartFourth
public import Kpz.Profile.WaveCommonBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Moments from a quartic spin expansion

The fourth moment of a candidate spatial probability law need not
be assumed. A nonnegative fourth difference of cosine transforms
gives integrability by Fatou's lemma and then the value by dominated
convergence. Positivity of the law is essential in this argument.
-/

@[expose] public section

noncomputable section

open Filter Set Real Asymptotics MeasureTheory
open scoped Topology

namespace Kpz.Profile.Quartic

variable {G F : ℝ → ℝ} {a B c : ℝ} {μ : Measure ℝ}

lemma little_quartic (hc : 0 < c)
    (h : F =O[𝓝 0] (fun k => |k|^(4+c))) :
    F =o[𝓝 0] (fun k => k^4) := by
  obtain ⟨C,hC,h⟩ := h.exists_pos
  apply isLittleO_iff.mpr
  intro ε hε
  have ht : Tendsto (fun k : ℝ => C * |k|^c) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun k : ℝ => C * |k|^c) := by fun_prop
    simpa only [abs_zero,Real.zero_rpow hc.ne',mul_zero] using hh.tendsto 0
  filter_upwards [h.bound,ht.eventually (gt_mem_nhds hε)] with k hk he
  apply hk.trans
  rw [Real.norm_of_nonneg (by positivity),Real.norm_eq_abs,abs_pow]
  by_cases hz : k = 0
  · simp [hz,Real.zero_rpow (show 4+c ≠ 0 by linarith)]
  rw [Real.rpow_add (abs_pos.mpr hz),show (4:ℝ) = (4:ℕ) by norm_num,
    Real.rpow_natCast,mul_comm (|k|^4),← mul_assoc]
  exact mul_le_mul_of_nonneg_right he.le (by positivity)

private lemma difference_limit
    (h : (fun k => F k - (1 - a*k^2 + B*k^4)) =o[𝓝 0] (fun k => k^4)) :
    Tendsto (fun n : ℕ =>
      2 * (3 - 4*F ((1/2:ℝ)^n) + F (2*(1/2:ℝ)^n)) / ((1/2:ℝ)^n)^4)
      atTop (𝓝 (24*B)) := by
  let E (x : ℝ) := (F x - (1 - a*x^2 + B*x^4)) / x^4
  have he : Tendsto E (𝓝 0) (𝓝 0) := h.tendsto_div_nhds_zero
  have hd : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using resolution_limit.const_mul 2
  have ht := ((he.comp hd).const_mul 32).sub ((he.comp resolution_limit).const_mul 8)
  have hu := ht.const_add (24*B)
  rw [mul_zero,mul_zero,sub_zero,add_zero] at hu
  apply hu.congr'
  filter_upwards with n
  simp only [Function.comp_apply,E]
  have hn := (resolution_pos n).ne'
  field_simp
  ring

private lemma fourth_identity {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    (x * sinc (k*x/2))^4 = 2 * (3 - 4*cos (k*x) + cos (2*k*x)) / k^4 := by
  by_cases hx : x = 0
  · simp [hx]
    norm_num
  have ht : cos (k*x) = 1 - 2 * sin (k*x/2)^2 := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using
      Real.cos_two_mul_eq_one_sub (k*x/2)
  rw [Real.sinc_of_ne_zero (by positivity),mul_assoc 2 k x,Real.cos_two_mul,ht]
  field_simp
  ring

variable [IsProbabilityMeasure μ]

private lemma fourth_integral (hF : ∀ k, F k = ∫ x, cos (k*x) ∂μ)
    {k : ℝ} (hk : k ≠ 0) :
    Integrable (fun x : ℝ => (x * sinc (k*x/2))^4) μ ∧
      (∫ x, (x * sinc (k*x/2))^4 ∂μ) = 2 * (3 - 4*F k + F (2*k)) / k^4 := by
  have hi (t : ℝ) : Integrable (fun x => cos (t*x)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hh : Integrable (fun x => 3 - 4*cos (k*x)) μ :=
    (integrable_const _).sub ((hi k).const_mul _)
  have hg : Integrable (fun x => 3 - 4*cos (k*x) + cos (2*k*x)) μ := hh.add (hi _)
  simp only [fourth_identity hk]
  refine ⟨(hg.const_mul 2).div_const _,?_⟩
  rw [integral_div,integral_const_mul,integral_add hh (hi _),
    integral_sub (integrable_const _) ((hi _).const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,← hF,← hF]

/-- The quartic coefficient in a cosine transform expansion determines
the fourth moment, without an a priori tail assumption. -/
theorem fourth_moment (hF : ∀ k, F k = ∫ x, cos (k*x) ∂μ)
    (h : (fun k => F k - (1 - a*k^2 + B*k^4)) =o[𝓝 0] (fun k => k^4)) :
    Integrable (fun x => x^4) μ ∧ (∫ x, x^4 ∂μ) = 24*B := by
  let P (k x : ℝ) := (x * sinc (k*x/2))^4
  have h₀ (x : ℝ) : P 0 x = x^4 := by simp [P]
  have hp (x : ℝ) : Continuous (fun k => P k x) := by unfold P; fun_prop
  have hi (n : ℕ) : Integrable (P ((1/2:ℝ)^n)) μ :=
    (fourth_integral hF (resolution_pos n).ne').1
  have he : Tendsto (fun n : ℕ => ∫ x, P ((1/2:ℝ)^n) x ∂μ) atTop (𝓝 (24*B)) := by
    apply (difference_limit h).congr'
    exact .of_forall fun n => (fourth_integral hF (resolution_pos n).ne').2.symm
  have hf : Integrable (fun x => x^4) μ := by
    have hh := Cut.bound_at_limit (f := P) (ν := μ) (b := fun _ => 24*B+1)
      (fun k => by unfold P; fun_prop) (fun k x => by unfold P; positivity) hp
      continuous_const resolution_limit
    apply (hh ?_).1.congr (.of_forall h₀)
    filter_upwards [he.eventually (gt_mem_nhds (show 24*B < 24*B+1 by linarith))] with n hn
    exact ⟨hi n,hn.le⟩
  refine ⟨hf,?_⟩
  apply tendsto_nhds_unique _ he
  apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => x^4) _ _ hf
  · filter_upwards with x
    rw [← h₀ x]
    exact (hp x).continuousAt.tendsto.comp resolution_limit
  · exact .of_forall fun n => (hi n).aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with x
    unfold P
    rw [Real.norm_eq_abs,abs_pow,abs_mul,mul_pow,show |x|^4 = x^4 by
      rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))

/-- If the spin response comes from a spatial probability law, its
dimensionless fourth moment is determined by the two expansion
coefficients. -/
theorem response_moments (hG : ContinuousAt G 0)
    (hF : ∀ k, 1 - k^2 * G k = ∫ x, cos (k*x) ∂μ)
    (hc : 0 < c)
    (h : (fun k => (1 - k^2 * G k) - (1 - G 0 * k^2 + B*k^4)) =O[𝓝 0]
        (fun k => |k|^(4+c))) :
    Integrable (fun x => x^4) μ ∧ Integrable (fun x => x^2) μ ∧
      (∫ x, x^2 ∂μ) = 2*G 0 ∧ (∫ x, x^4 ∂μ) = 24*B ∧
      (G 0 ≠ 0 → (∫ x, x^4 ∂μ) / (∫ x, x^2 ∂μ)^2 = 6*B / (G 0)^2) := by
  obtain ⟨hi,h₄⟩ := fourth_moment (F := fun k => 1 - k^2 * G k) (a := G 0) (B := B)
    hF (little_quartic hc h)
  have h₂ : (∫ x, x^2 ∂μ) = 2*G 0 := by
    have hu := (Frequency.FinitePart.law_fourth 1 hG hi (by simpa only [one_mul] using hF)).1
    linarith only [hu]
  have hi₂ : Integrable (fun x => x^2) μ := by
    apply ((integrable_const (1:ℝ)).add hi).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change x^2 ≤ 1+x^4
    nlinarith [sq_nonneg (x^2-1)]
  refine ⟨hi,hi₂,h₂,h₄,fun hz => ?_⟩
  rw [h₂,h₄]
  field_simp
  ring

end Kpz.Profile.Quartic
