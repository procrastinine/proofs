module

public import Mbl.LateTime.Gradient

/-!
# Dimension-free exponential moments on a torus

Choose the starting point uniformly and independently of the centered
displacement. At each path parameter the translated point is still
uniform and independent of the displacement. Jensen's inequality then
reduces a nonlinear exponential moment to the moment of a linear form
in independent bounded variables.
-/

@[expose] public section
noncomputable section

open MeasureTheory UnitAddTorus Finset
open scoped unitInterval

namespace Mbl.LateTime

variable {ι : Type*} [Fintype ι]
    {f : UnitAddTorus ι → ℝ} {g : UnitAddTorus ι → ι → ℝ}

namespace PhaseGradient

private theorem translated_exp (h : PhaseGradient f g) :
    (∫ x, ∫ p, Real.exp (along_path g x p) ∂sampling ι ∂haar ι) =
    ∫ x, ∫ p, Real.exp (directional g x p.1) ∂sampling ι ∂haar ι := by
  have ht : Continuous (Function.uncurry fun (x : UnitAddTorus ι) (p : (ι → I) × I) =>
      Real.exp (along_path g x p)) := (h.path_continuous continuous_fst continuous_snd).rexp
  have hd : Continuous (Function.uncurry fun (x : UnitAddTorus ι) (p : (ι → I) × I) =>
      Real.exp (directional g x p.1)) :=
    (h.directional_continuous continuous_fst continuous_snd.fst).rexp
  rw [integral_integral_swap (compact_integrable ht),
    integral_integral_swap (compact_integrable hd)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact integral_add_right_eq_self (fun x => Real.exp (directional g x p.1))
    (turns p.2 (velocity p.1))

private theorem directional_exp (h : PhaseGradient f g) (x : UnitAddTorus ι) :
    (∫ p, Real.exp (directional g x p.1) ∂sampling ι) ≤ Real.exp ((∑ i, g x i ^ 2) / 8) := by
  have hd : Continuous (fun p : (ι → I) × I => Real.exp (directional g x p.1)) :=
    (h.directional_continuous continuous_const continuous_fst).rexp
  rw [sampling, integral_prod _ (compact_integrable hd)]
  simp only [integral_const, probReal_univ, one_smul]
  exact velocity_exp (g x)

/-- The mean need not be replaced by a median, and a pointwise uniform
gradient bound is unnecessary for this comparison. -/
theorem exp_mean (h : PhaseGradient f g) :
    (∫ x, Real.exp ((∫ y, f y ∂haar ι) - f x) ∂haar ι) ≤
    ∫ x, Real.exp ((∑ i, g x i ^ 2) / 8) ∂haar ι := by
  have ht : Continuous (Function.uncurry fun (x : UnitAddTorus ι) (p : (ι → I) × I) =>
      Real.exp (along_path g x p)) := (h.path_continuous continuous_fst continuous_snd).rexp
  have hd : Continuous (Function.uncurry fun (x : UnitAddTorus ι) (p : (ι → I) × I) =>
      Real.exp (directional g x p.1)) :=
    (h.directional_continuous continuous_fst continuous_snd.fst).rexp
  have hsum : Continuous (fun x => Real.exp ((∑ i, g x i ^ 2) / 8)) := by
    apply Continuous.rexp
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp h.continuous_gradient).pow _
  calc
    _ ≤ ∫ x, ∫ p, Real.exp (along_path g x p) ∂sampling ι ∂haar ι := by
      refine integral_mono (compact_integrable (continuous_const.sub h.continuous).rexp)
        (compact_integrable (μ := (haar ι).prod (sampling ι)) ht).integral_prod_left ?_
      intro x
      dsimp only
      rw [← h.mean_difference x]
      exact exp_average (h.path_continuous continuous_const continuous_id)
    _ = _ := h.translated_exp
    _ ≤ _ := integral_mono
      (compact_integrable (μ := (haar ι).prod (sampling ι)) hd).integral_prod_left
      (compact_integrable hsum) (h.directional_exp)

/-- Exponential moment for every real tilt, including both signs. -/
theorem centered_exp (h : PhaseGradient f g) {D : ℝ} (hg : ∀ x, ∑ i, g x i ^ 2 ≤ D) (s : ℝ) :
    (∫ x, Real.exp (s * (f x - ∫ y, f y ∂haar ι)) ∂haar ι) ≤ Real.exp (s^2 * D / 8) := by
  have hh := (h.scaled (-s)).exp_mean
  simp_rw [integral_const_mul, neg_mul, neg_sub_neg, ← mul_sub] at hh
  apply hh.trans
  have hc : Continuous (fun x => Real.exp ((∑ i, (-(s * g x i)) ^ 2) / 8)) := by
    apply Continuous.rexp
    apply Continuous.div_const
    exact continuous_finsetSum _ fun i _ =>
      (continuous_const.mul ((continuous_apply i).comp h.continuous_gradient)).neg.pow _
  have hle (x) : Real.exp ((∑ i, (-(s * g x i)) ^ 2) / 8) ≤ Real.exp (s^2 * D / 8) := by
    simp only [neg_sq, mul_pow, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg x) (sq_nonneg _)) (by norm_num))
  simpa only [integral_const, probReal_univ, one_smul] using!
    integral_mono (compact_integrable (μ := haar ι) hc) (integrable_const _) hle

end PhaseGradient

end Mbl.LateTime
