module

public import Squeezing.MixedNoiseCriterion

@[expose] public section

/-!
# Leading cost of noisy optimal readout

In the regime of vanishing squeezing cost the true optimum after
averaging is asymptotic to the unrotated optimum plus the noise
penalty. This comparison holds even if the contrast tends to zero.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Mixed Filter
open scoped NNReal Topology

namespace Centered

variable {N : ℕ} {ρ : Op N}

theorem trial_positive (h : Centered ρ) (hp : magnetization ρ ≠ 0) : 0 < trialCost ρ :=
  div_pos ((sq_pos_of_ne_zero hp).trans_le h.det_lower) (by positivity)

theorem cost_positive (h : Centered ρ) (hp : magnetization ρ ≠ 0) : 0 < cost ρ := by
  have ht := h.trial_positive hp
  exact lt_of_lt_of_le (by positivity) (h.cost_bounds hp).1

theorem trial_le (h : Centered ρ) (hp : magnetization ρ ≠ 0) :
    trialCost ρ ≤ (1+trialCost ρ)*cost ρ := by
  have ht := h.trial_positive hp
  have hc := h.cost_positive hp
  have hl := (h.cost_bounds hp).1
  rw [div_le_iff₀ (by positivity)] at hl
  linear_combination hl + trialCost ρ*cost ρ*h.contrast

theorem ratio_bounds (h : Centered ρ) (hp : magnetization ρ ≠ 0) (d : ℝ≥0) :
    1/(1+trialCost (common d ρ)) ≤ cost (common d ρ)/(cost ρ + penalty ρ d) ∧
    cost (common d ρ)/(cost ρ + penalty ρ d) ≤ Real.exp (2*(d:ℝ))*(1+trialCost ρ) := by
  have hc := h.cost_positive hp
  have ht := h.trial_positive hp
  have hu := h.penalty_nonnegative d
  have hr := h.rotate d
  have hp' := h.polarized d hp
  have ht' := hr.trial_positive hp'
  obtain ⟨hl,hh⟩ := h.trial_comparison hp d
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linear_combination (h.cost_bounds hp).2 + hl + hr.trial_le hp'
  · rw [div_le_iff₀ (by positivity)]
    linear_combination (hr.cost_bounds hp').2 + hh +
      Real.exp (2*(d:ℝ))*h.trial_le hp + Real.exp (2*(d:ℝ))*trialCost ρ*hu

end Centered

variable {N : ℕ → ℕ} {ρ : (n : ℕ) → Op (N n)} {d : ℕ → ℝ≥0}

theorem cost_ratio (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hw : Vanishing (fun n => common (d n) (ρ n))) :
    Tendsto (fun n => cost (common (d n) (ρ n)) /
      (cost (ρ n) + penalty (ρ n) (d n))) atTop (𝓝 1) := by
  obtain ⟨h₀,ht⟩ := (gaussian_iff h d).mp hw
  obtain ⟨hp,hj⟩ := (vanishing_iff h).mp h₀
  have hr : ∀ᶠ n in atTop, Centered (common (d n) (ρ n)) :=
    h.mono fun _ hn => hn.rotate _
  have hk := ((vanishing_iff hr).mp hw).2
  have hd := variance_vanishes h (relative_vanishes h hp ht)
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).div (hk.const_add 1) (by norm_num)
  have hu := (hd.const_mul 2).rexp.mul (hj.const_add 1)
  rw [add_zero,div_one] at hl
  rw [mul_zero,Real.exp_zero,add_zero,mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · exact (h.and hp).mono fun _ hn => (hn.1.ratio_bounds hn.2 _).1
  · exact (h.and hp).mono fun _ hn => (hn.1.ratio_bounds hn.2 _).2

theorem scaled_cost (h : ∀ᶠ n in atTop, Centered (ρ n))
    (hw : Vanishing ρ) (ht : Tendsto (fun n => penalty (ρ n) (d n)) atTop (𝓝 0))
    {z : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto (fun n => z n*cost (ρ n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => z n*penalty (ρ n) (d n)) atTop (𝓝 b)) :
    Tendsto (fun n => z n*cost (common (d n) (ρ n))) atTop (𝓝 (a+b)) := by
  have hr := cost_ratio h ((gaussian_iff h d).mpr ⟨hw,ht⟩)
  have hp := ((vanishing_iff h).mp hw).1
  have hu := (ha.add hb).mul hr
  rw [mul_one] at hu
  apply hu.congr'
  filter_upwards [h,hp] with n hn hp'
  have hi := hn.cost_positive hp'
  have hj := hn.penalty_nonnegative (d n)
  rw [←mul_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Squeezing.MixedNoise
