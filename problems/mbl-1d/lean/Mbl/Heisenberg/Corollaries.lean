module

public import Mbl.Heisenberg.Theorem
public import Mbl.Heisenberg.Interpretation.Consequences

/-!
# Physical consequences of Theorem 1.1

These statements use the explicit sufficient disorder threshold. The spin
profile is averaged over the fields. The wall and correlation estimates
hold for almost every sample.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Real
open scoped Topology

variable {W : ℝ}

theorem exponent_lt_eighth (hW : 1 < W) (hL : 1000 ≤ log (log W)) :
    exponent (1/262144) W < 1/8 := by
  have ha : 1001 ≤ log W := by linarith [log_le_sub_one_of_pos (log_pos hW)]
  have hb : 8 ≤ exp 3 := by
    have hc : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have hd := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc 3
    rw [← exp_nat_mul] at hd
    norm_num at hd
    exact hd
  have hp := mul_le_mul ha hL (by norm_num) (log_pos hW).le
  calc
    exponent (1/262144) W < exp (-3) := exp_lt_exp.mpr (by linarith)
    _ ≤ 1/8 := by rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hb

/-- A diffusive profile with positive diffusion coefficient would have
a strictly positive limit here. -/
theorem heisenberg_diffusion_limit (hW : 1 < W) (hL : 1000 ≤ log (log W)) :
    Tendsto (fun t : ℝ => secondMoment W t / t) atTop (𝓝 0) :=
  (heisenberg_explicit hW hL).1.diffusion_limit
    ((exponent_lt_eighth hW hL).trans (by norm_num))

/-- A single observation at any time through L⁴, with the same lower
threshold on L for all observation times and volumes through the cut. -/
theorem heisenberg_wall_polynomial (hW : 1 < W) (hL : 1000 ≤ log (log W)) (x : ℤ) :
    ∀ᵐ ω ∂Experiment.law, ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, |t| ≤ L^4 →
      let A := {n : ℕ | √L ≤ (n:ℝ)}
      (∀ l r : ℤ, l ≤ x → x+1 ≤ r →
        Experiment.probability (Finset.Icc l r) W ω x t A ≤ exp (-(√L)/2)) ∧
      (lineWallLaw W ω x t).real A ≤ exp (-(√L)/2) := by
  have hz : 4 * exponent (1/262144) W < 1/2 := by linarith [exponent_lt_eighth hW hL]
  have h := (heisenberg_explicit hW hL).2.1.polynomial hz x
  simp_rw [wallTail_eq_measure, lineWallTail_eq_measure] at h
  simp_rw [Experiment.probability_eq]
  exact h

/-- At each fixed finite inverse temperature, the connected real
autocorrelation is neither absolutely integrable on a time tail nor
bounded at late times by a constant times a faster decaying power. -/
theorem heisenberg_slow_relaxation (hW : 1 < W) (hL : 1000 ≤ log (log W)) (β : ℝ) :
    ∀ᵐ ω ∂Experiment.law,
      (∀ a : ℝ, ¬ IntegrableOn (thermalCorr W ω β) (Set.Ioi a)) ∧
      ∀ a : ℝ, exponent (1/262144) W < a →
        ¬ Asymptotics.IsBigO atTop (thermalCorr W ω β) (fun t : ℝ => t^(-a)) := by
  have h := (heisenberg_explicit hW hL).2.2 β
  have hz : exponent (1/262144) W < 1 := (exponent_lt_eighth hW hL).trans (by norm_num)
  exact (h.not_integrable hz).and (h.not_isBigO hz)

/-- Fix a desired power first, then choose the disorder. At that fixed
strength the second moment grows strictly more slowly than this power,
and the real autocorrelation cannot be bounded by its reciprocal. -/
theorem heisenberg_any_power {a : ℝ} (ha : 0 < a) :
    ∀ᶠ W : ℝ in atTop,
      Tendsto (fun t : ℝ => secondMoment W t / t^a) atTop (𝓝 0) ∧
      ∀ β : ℝ, ∀ᵐ ω ∂Experiment.law,
        ¬ Asymptotics.IsBigO atTop (thermalCorr W ω β) (fun t : ℝ => t^(-a)) := by
  have hl := tendsto_log_atTop.comp tendsto_log_atTop
  have hr : Tendsto (fun W : ℝ => exponent (1/262144) W) atTop (𝓝 0) := by
    have ht := (tendsto_log_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 1/262144)).atTop_mul_atTop₀ hl
    simpa only [exponent, Function.comp_def, neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  filter_upwards [eventually_gt_atTop (1:ℝ), hl.eventually (eventually_ge_atTop 1000),
    hr.eventually (gt_mem_nhds ha)] with W hW hL hζ
  let ζ := exponent (1/262144) W
  have hz : 0 < ζ := exp_pos _
  refine ⟨?_,fun β => (heisenberg_slow_relaxation hW hL β).mono fun ω hw => hw.2 a hζ⟩
  obtain ⟨C,hC,h⟩ := (heisenberg_explicit hW hL).1
  have hd := (tendsto_rpow_neg_atTop (sub_pos.mpr hζ)).const_mul (C * 2^ζ)
  rw [mul_zero] at hd
  refine squeeze_zero' ?_ ?_ hd
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (h t).2.1 (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht' := zero_lt_one.trans_le ht
  change secondMoment W t / t^a ≤ C * 2^ζ * t^(-(a-ζ))
  rw [neg_sub, rpow_sub ht', ← mul_div_assoc, mul_assoc, ← mul_rpow (by norm_num) ht'.le]
  exact div_le_div_of_nonneg_right ((h t).2.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) (by rw [abs_of_pos ht']; linarith) hz.le) hC.le))
    (by positivity)

end Mbl.Heisenberg
