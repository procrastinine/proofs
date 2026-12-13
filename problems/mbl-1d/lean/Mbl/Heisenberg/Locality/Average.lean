module

public import Mbl.Heisenberg.Locality.Translation
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Disorder-averaged spin profile

The finite-volume correlation depends continuously on the longitudinal
fields. Uniform convergence over the fields gives measurability of the
infinite-volume limit, and translation invariance of the field law makes
its mean a function of the separation. At every fixed time the second
spatial moment is absolutely summable.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory
open scoped Topology

theorem continuous_H (Λ : Finset ℤ) (W : ℝ) : Continuous (H Λ W) := by
  unfold H
  refine continuous_finsetSum _ fun i _ => continuous_const.add ?_
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.mul (continuous_apply i)).div_const _)).smul continuous_const

theorem continuous_propagator (Λ : Finset ℤ) (W t : ℝ) :
    Continuous (fun ω => propagator (H Λ W ω) t) := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous.comp
    ((continuous_const (y := t)).smul
      ((continuous_const (y := Complex.I)).smul (continuous_H Λ W)))

theorem continuous_finiteCorr (Λ : Finset ℤ) (W : ℝ) (i j : ℤ) (t : ℝ) :
    Continuous (fun ω => finiteCorr Λ W ω i j t) := by
  have h := continuous_propagator Λ W t
  have ht := (Matrix.traceLinearMap (Config Λ) ℝ ℂ).toContinuousLinearMap.continuous
  exact (Complex.continuous_re.comp (ht.comp
    (continuous_const.mul ((h.mul continuous_const).mul h.star)))).div_const _

/-- Continuity in all fields for the product topology. -/
theorem continuous_lineCorr (W : ℝ) (i j : ℤ) (t : ℝ) :
    Continuous (fun ω => lineCorr W ω i j t) := by
  have hu : TendstoUniformly (fun Γ ω => finiteCorr Γ W ω i j t)
      (fun ω => lineCorr W ω i j t) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (4 * Real.exp (8 * |t|))
    rw [mul_zero] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (Icc (j-n) (j+n))] with Γ hΓ
    intro ω
    rw [dist_comm, Real.dist_eq]
    exact (finiteCorr_error W ω i j t n hΓ).trans_lt hn
  exact hu.continuous (Eventually.of_forall (fun Γ => continuous_finiteCorr Γ W i j t)).frequently

theorem integrable_finiteCorr (Λ : Finset ℤ) (W : ℝ) (i j : ℤ) (t : ℝ) :
    Integrable (fun ω => finiteCorr Λ W ω i j t) disorder := by
  refine Integrable.of_bound (continuous_finiteCorr _ _ _ _ _).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact finiteCorr_le_one _ _ _ _ _ _

theorem integrable_lineCorr (W : ℝ) (i j : ℤ) (t : ℝ) :
    Integrable (fun ω => lineCorr W ω i j t) disorder := by
  refine Integrable.of_bound (continuous_lineCorr _ _ _ _).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    exact lineCorr_le_one _ _ _ _ _

/-- Mean polarization at site `r` after preparing the origin up at time zero. -/
def spinProfile (W : ℝ) (r : ℤ) (t : ℝ) : ℝ :=
  ∫ ω, lineCorr W ω 0 r t ∂disorder

theorem integral_lineCorr (W : ℝ) (i j : ℤ) (t : ℝ) :
    (∫ ω, lineCorr W ω i j t ∂disorder) = spinProfile W (j-i) t := by
  have h := shift_preserving i
  have hm : AEStronglyMeasurable (fun ω => lineCorr W ω 0 (j-i) t) (disorder.map (shift i)) :=
    (continuous_lineCorr _ _ _ _).aestronglyMeasurable
  have he := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at he
  simpa only [spinProfile, lineCorr_shift, add_zero, add_sub_cancel] using he.symm

theorem abs_integral_bound {f : (ℤ → ℝ) → ℝ} {C : ℝ} (h : ∀ ω, |f ω| ≤ C) :
    |∫ ω, f ω ∂disorder| ≤ C := by
  have hb := norm_integral_le_of_norm_le_const (μ := disorder) (f := f) (C := C)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hb

theorem spinProfile_decay (W : ℝ) (r : ℤ) (t : ℝ) :
    |spinProfile W r t| ≤ 4 * Real.exp (8 * |t|) * (1/2 : ℝ)^r.natAbs := by
  refine abs_integral_bound fun ω => ?_
  simpa only [zero_sub, Int.natAbs_neg] using lineCorr_decay W ω 0 r t

theorem spinProfile_le_one (W : ℝ) (r : ℤ) (t : ℝ) : |spinProfile W r t| ≤ 1 :=
  abs_integral_bound fun ω => lineCorr_le_one W ω 0 r t

/-- The error bound is uniform over the displacement to the first site.
Only a buffer around the evolved spin is needed. -/
theorem integral_finiteCorr_error (W : ℝ) (i j : ℤ) (t : ℝ) (n : ℕ)
    {Γ : Finset ℤ} (hΓ : Icc (j-n) (j+n) ⊆ Γ) :
    |(∫ ω, finiteCorr Γ W ω i j t ∂disorder) - spinProfile W (j-i) t| ≤
      4 * Real.exp (8 * |t|) * (1/2 : ℝ)^n := by
  rw [← integral_lineCorr, ← integral_sub
    (integrable_finiteCorr _ _ _ _ _) (integrable_lineCorr _ _ _ _)]
  exact abs_integral_bound fun ω => finiteCorr_error W ω i j t n hΓ

theorem summable_geometric_moment (t : ℝ) :
    Summable fun r : ℤ => (r : ℝ)^2 * (4 * Real.exp (8 * |t|) * (1/2 : ℝ)^r.natAbs) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/2 : ℝ)‖ < 1)).mul_left (4 * Real.exp (8 * |t|))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast, Int.natAbs_natCast, Int.cast_neg,
    Int.natAbs_neg, neg_sq, mul_left_comm] using h

theorem summable_moment (W t : ℝ) : Summable fun r : ℤ => (r : ℝ)^2 * spinProfile W r t := by
  refine Summable.of_norm_bounded (summable_geometric_moment t) fun r => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (spinProfile_decay W r t) (sq_nonneg _)

end Mbl.Heisenberg
