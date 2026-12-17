import Kpz.ModeExclusion.PulsePairing

/-!
# A spin cost at the last subdivision controls the one-row cost

A Poisson sample at intensity at most one contains exactly one mark
with probability at least the intensity divided by e. Thus all errors
of the pairing, including those quadratic in a single spin cut, use
only the same upper estimate at the dyadic intensities.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace Kpz.ModeExclusion.Poisson

open Kpz.Profile

variable {X H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]


variable [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
  {f b : List X → ℝ} {P : Pairing X H E}

theorem Pulse.one_cost (h : Pulse ν f b) (ρ : ℝ≥0) :
    Real.exp (-(ρ:ℝ)) * ρ * single ν b ≤ cost ν b ρ := by
  let F (n : ℕ) := if n = 1 then single ν b else 0
  have he : (∫ n, F n ∂poissonMeasure ρ) = Real.exp (-(ρ:ℝ)) * ρ * single ν b := by
    rw [integral_poissonMeasure,tsum_eq_single 1]
    · simp [F]
    · intro n hn
      simp [F,hn]
  rw [←he]
  refine integral_mono_of_nonneg (.of_forall fun n => ?_) (h.spin_cost ρ).1 (.of_forall fun n => ?_)
  · dsimp [F]
    split
    · exact h.spin.single_nonneg
    · exact le_rfl
  · dsimp [F]
    split
    · subst n
      exact h.spin.fixed_one.ge
    · exact h.spin.fixed_nonneg n

theorem Pulse.single_bound (h : Pulse ν f b) {r : ℝ≥0} {k : ℕ} {B : ℝ}
    (hr : (r:ℝ) ≤ 2^k) (hb : cost ν b (r/2^k) ≤ B/2^k) :
    (r:ℝ) * single ν b ≤ Real.exp 1 * B := by
  let ρ := r/2^k
  have hρ : (ρ:ℝ) = (r:ℝ)/2^k := by simp [ρ]
  have hp : (ρ:ℝ) ≤ 1 := by rw [hρ,div_le_one (by positivity)]; exact hr
  have he := (h.one_cost ρ).trans hb
  rw [mul_assoc,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),hρ,
    div_mul_eq_mul_div,←mul_div_assoc] at he
  refine ((div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^k)).mp he).trans ?_
  have hB : 0 ≤ B := by
    simpa using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mp ((h.spin.cost_nonneg _).trans hb)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp) hB

theorem Pairing.MeasurableCosts.displacement (h : P.MeasurableCosts) (r : ℝ≥0) (k : ℕ)
    (hr : (r:ℝ) ≤ 2^k) {B : ℝ} (hb : ∀ j ≤ k, cost ν P.spin (r/2^j) ≤ B/2^j)
    {g : X → ℝ} (hg : Integrable g ν)
    (he : ∀ x, P.remainder [x] ≤ g x + P.spin [x]) :
    (∫ p, ‖P.V (rows p.1 p.2) P.Y - P.Y‖ ∂sampleLaw r ν) ≤
      (r:ℝ) * (∫ x, g x ∂ν) + ((k+1)/2 + 3*Real.exp 1/2)*B + ‖P.D‖^2/2 := by
  have hp := h.pulse ν
  have hm : Measurable (fun x => P.spin [x]) := by
    simpa [Function.comp_def, rows, List.ofFn_succ] using
      (hp.spin.measurable 1).comp (show Measurable (fun x : X => fun _ : ℕ => x) by fun_prop)
  obtain ⟨c,hc⟩ := h.bounded
  have hs : Integrable (fun x => P.spin [x]) ν :=
    (integrable_const (c^2)).mono' hm.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hp.spin.nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
  have h₁ : single ν P.remainder ≤ (∫ x, g x ∂ν) + single ν P.spin := by
    unfold single
    rw [←integral_add hg hs]
    exact integral_mono_of_nonneg (.of_forall fun x => hp.remainder.nonneg _) (hg.add hs)
      (.of_forall he)
  have h₂ := hp.single_bound hr (hb k le_rfl)
  have h₃ : (r:ℝ)^2 / 2^k * (single ν P.spin / 2) ≤ (r:ℝ) * single ν P.spin / 2 := by
    have ht : (r:ℝ)^2 / 2^k ≤ r := by
      rw [div_le_iff₀ (by positivity),sq]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hp.spin.single_nonneg)
      (by norm_num)
  apply (h.motion r k hb).trans
  linarith only [mul_le_mul_of_nonneg_left h₁ (NNReal.coe_nonneg r),h₂,h₃]

end Kpz.ModeExclusion.Poisson
