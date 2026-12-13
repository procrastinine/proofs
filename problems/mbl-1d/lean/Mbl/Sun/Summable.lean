module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Summability from a mean square estimate

The random variables can be dependent. The result will be applied to
different portions of a common disorder sample.
-/

@[expose] public section

namespace Mbl.Sun

open MeasureTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem root_moment {X : Ω → ℝ} (hn : ∀ x, 0 ≤ X x)
    (hi : Integrable X μ) :
    eLpNorm (fun x => Real.sqrt (X x)) 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, X x ∂μ)) := by
  have ha : AEStronglyMeasurable (fun x => Real.sqrt (X x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hp : MemLp (fun x => Real.sqrt (X x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq ha]
    simp only [Real.sq_sqrt (hn _)]
    exact hi
  rw [hp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp), ENNReal.toReal_ofNat,
    Real.sqrt_eq_rpow (∫ x, X x ∂μ), one_div]
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (hn _)]

theorem summable_sqrt_ae {X : ℕ → Ω → ℝ} {B : ℕ → ℝ}
    (hn : ∀ n x, 0 ≤ X n x) (hi : ∀ n, Integrable (X n) μ)
    (hb : ∀ n, (∫ x, X n x ∂μ) ≤ B n)
    (hs : Summable fun n => Real.sqrt (B n)) :
    ∀ᵐ x ∂μ, Summable (fun n => Real.sqrt (X n x)) := by
  let f (n : ℕ) (x : Ω) := Real.sqrt (X n x)
  have ht : (∑' n, eLpNorm (f n) 2 μ) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ∑' n, ENNReal.ofReal (Real.sqrt (B n)))
      (tsum_le_tsum fun n => ?_) ?_)
    · rw [show eLpNorm (f n) 2 μ = _ from root_moment (hn n) (hi n)]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hb n))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => Real.sqrt_nonneg _) hs]
      exact ENNReal.ofReal_lt_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : 1 ≤ (2 : ℝ≥0∞)) ht]
    with x hx
  simpa only [f, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hx

end Mbl.Sun
