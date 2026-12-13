import Gacs.MarkedProduct

/-!
# A bound uniform in the sizes of disjoint groups

The evolution assumption is the forward equation for the expected
product of scores, with one term for each active group. An absolutely
continuous exposure counts time in each group separately. This allows
different starting times and measurable controls.
-/

noncomputable section
open Finset Real MeasureTheory Set

namespace Gacs.Detection

variable {I X Ω : Type*} [Fintype I] [DecidableEq I] [Fintype X] [MeasurableSpace Ω]

theorem exposure {a b : ℝ} (hab : a ≤ b) {f y : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv f t ≤ deriv y t * f t) :
    exp (-y b) * f b ≤ exp (-y a) * f a := by
  have hv := hy.neg.continuousOn
  have hc := ((convex_uIcc a b).isPreconnected.image (-y) hv).convex
  obtain ⟨_,hl⟩ := (contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by decide) hc (isCompact_uIcc.image_of_continuousOn hv)
  have he := hl.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hy.neg
  have e := (he.fun_mul hf).integral_deriv_eq_sub
  simp only [Function.comp_apply, Pi.neg_apply] at e
  apply sub_nonpos.mp
  rw [← e, intervalIntegral.integral_of_le hab]
  apply integral_nonpos_of_ae
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hy.ae_differentiableAt, ae_restrict_of_ae hf.ae_differentiableAt]
    with t ht hu hy' hf'
  have hu' : t ∈ uIcc a b := Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hu)
  have dh := (hy' hu').hasDerivAt.neg.exp.mul (hf' hu').hasDerivAt
  change deriv ((fun z => exp ((-y) z)) * f) t ≤ 0
  rw [dh.deriv, Pi.neg_apply]
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos (-y t)).le]

/-- The unnormalized vectors in the record integral may include arbitrary
additional orthogonal coordinates. Rates are required only almost everywhere. -/
theorem moments {a b γ : ℝ} (hab : a ≤ b) (hγ : 0 < γ)
    (h T : I → ℝ) (μ : ℝ → Measure Ω) (z : ℝ → Ω → Cut I X)
    (S : ℝ → Finset I) (f y : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hy : AbsolutelyContinuousOnInterval y a b)
    (start : f a ≤ ∏ i, 8*h i^2/γ)
    (time : y b - y a ≤ ∑ i, 9*T i)
    (flow : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Integrable (fun ω => (z t ω).value γ) (μ t) ∧
      Integrable (fun ω => (z t ω).rate γ (S t)) (μ t) ∧
      f t = (∫ ω, (z t ω).value γ ∂μ t) ∧
      deriv f t = (∫ ω, (z t ω).rate γ (S t) ∂μ t) ∧
      deriv y t = 9 * (S t).card)
    (fin : f b = (∫ ω, (z b ω).value γ ∂μ b))
    (hfin : Integrable (fun ω => (z b ω).value γ) (μ b))
    (hi : Integrable (fun ω =>
        ∑ x, (∏ i, (z b ω).q i x) * (z b ω).v x ^ 2) (μ b)) :
    (∫ ω, ∑ x, (∏ i, (z b ω).q i x) * (z b ω).v x ^ 2 ∂μ b) ≤
      ∏ i, exp (9*T i) * (8*h i^2/γ) := by
  have hd : ∀ᵐ t ∂volume.restrict (Ioc a b), deriv f t ≤ deriv y t * f t := by
    filter_upwards [flow] with t ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht
    rw [h₃,h₄,h₅, ← integral_const_mul]
    exact integral_mono h₂ (h₁.const_mul _) fun ω => (z t ω).joint hγ (S t)
  have he := mul_le_mul_of_nonneg_left (exposure hab hf hy hd) (exp_pos (y b)).le
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← mul_assoc, ← exp_add, ← sub_eq_add_neg] at he
  refine (integral_mono hi hfin fun ω => (z b ω).terminal hγ).trans ?_
  rw [← fin, prod_mul_distrib, ← exp_sum]
  exact he.trans ((mul_le_mul_of_nonneg_left start (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr time) (prod_nonneg fun _ _ => by positivity)))

end Gacs.Detection
