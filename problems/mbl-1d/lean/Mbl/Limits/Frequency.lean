module

public import Mbl.Limits.Projection
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The zero-frequency atom and the conserved projection

A probability measure representing the correlation has a mass at
zero equal to the squared norm of the invariant projection. Indeed
the symmetric average of the characteristic function is an integral
of the sinc kernel, which converges boundedly to the indicator of
zero. Pointwise convergence on one orbit then implies weak
convergence of the representing probability measures.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

/-- Probability carried by exactly zero frequency. -/
def atom (μ : ProbabilityMeasure ℝ) : ℝ := (μ : Measure ℝ).real {0}

lemma sinc_limit (x : ℝ) :
    Tendsto (fun r : ℝ => Real.sinc (r * x)) atTop
      (𝓝 (({0} : Set ℝ).indicator (fun _ => 1) x)) := by
  by_cases h : x = 0
  · simp [h]
  rw [Set.indicator_of_notMem (by simpa using h : x ∉ ({0} : Set ℝ))]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun r => (1 / |x|) / r) (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.norm_eq_abs, Real.sinc_of_ne_zero (mul_ne_zero hr.ne' h),
    abs_div, abs_mul, abs_of_pos hr, div_div, mul_comm r |x|]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma integral_sinc_limit (μ : ProbabilityMeasure ℝ) :
    Tendsto (fun r : ℝ => ∫ x, Real.sinc (r * x) ∂(μ : Measure ℝ)) atTop (𝓝 (atom μ)) := by
  have he : atom μ = ∫ x, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) x ∂(μ : Measure ℝ) := by
    rw [integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (Real.continuous_sinc.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    (integrable_const _) (Eventually.of_forall sinc_limit)
  exact (Real.norm_eq_abs _).trans_le (Real.abs_sinc_le_one _)

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : ℕ → Dynamics E} {D : Dynamics E} {x : E}
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}

/-- A frequency law is specified by the full complex correlation. -/
def HasLaw (D : Dynamics E) (x : E) (ν : ProbabilityMeasure ℝ) : Prop :=
  ∀ t : ℝ, ⟪x, D.U t x⟫_ℂ = charFun (ν : Measure ℝ) t

theorem HasLaw.mean (h : D.HasLaw x ν) {r : ℝ} (hr : 0 < r) :
    ⟪x, D.mean (-r) r x⟫_ℂ = ((∫ y, Real.sinc (r * y) ∂(ν : Measure ℝ) : ℝ) : ℂ) := by
  rw [D.mean_inner]
  rw [show (fun t => ⟪x, D.U t x⟫_ℂ) = charFun (ν : Measure ℝ) from funext h]
  rw [integral_charFun_Icc hr, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_sub, Complex.ofReal_neg, sub_neg_eq_add, ← two_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (show (2 : ℝ) * r ≠ 0 by positivity)) _

/-- Identification of memory with the atom of the representing law. -/
theorem HasLaw.memory_eq_atom (h : D.HasLaw x ν) : D.memory x = atom ν := by
  have hw : Tendsto (fun r : ℝ => r - -r) atTop atTop := by
    simpa only [sub_neg_eq_add, id_eq] using
      (tendsto_id (α := ℝ) (x := atTop)).atTop_add_atTop tendsto_id
  have hm := D.mean_ergodic (a := fun r => -r) (b := id) hw x
  have hl := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hm
  rw [D.inner_conserved] at hl
  have ht := (Complex.continuous_ofReal.tendsto (atom ν)).comp (integral_sinc_limit ν)
  apply Complex.ofReal_injective
  refine tendsto_nhds_unique (hl.congr' ?_) ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact h.mean hr

omit [CompleteSpace E] in
/-- No choice of a common eigenbasis is needed for weak convergence. -/
theorem Converges.weak (h : Converges F D x) (hf : ∀ n, (F n).HasLaw x (μ n))
    (hd : D.HasLaw x ν) : Tendsto μ atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp_rw [← hd t, fun n => (hf n t).symm]
  exact tendsto_const_nhds.inner (h t)

end Dynamics

end Mbl.Limits
