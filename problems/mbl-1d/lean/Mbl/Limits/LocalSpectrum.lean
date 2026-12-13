module

public import Mbl.Limits.FrequencyBand
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slow relaxation from a local overlap

A trial vector A need only belong to the domain of the generator. Its
overlap with the measured vector x controls every observation interval
on which its drift is small. This applies to centered observables in
the Hilbert space of any stationary state.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Dynamics E} {x A v : E} {T f R : ℝ}

/-- A derivative at zero gives a uniform drift bound along the orbit. -/
theorem drift (hv : HasDerivAt (fun t => D.U t A) v 0) (t : ℝ) :
    ‖D.U t A - A‖ ≤ ‖v‖ * |t| := by
  have hd (s : ℝ) : HasDerivAt (fun r => D.U r A) (D.U s v) s := by
    have h := HasDerivAt.comp_sub_const (f := fun r => D.U r A) s s
      (show HasDerivAt (fun r => D.U r A) v (s-s) by simpa using hv)
    let U := (D.U s).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have he := U.hasFDerivAt.comp_hasDerivAt s h
    change HasDerivAt (fun r => D.U s (D.U (r-s) A)) (D.U s v) s at he
    simpa only [← D.add, add_sub_cancel] using he
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => D.U r A) (f' := fun r => D.U r v)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s _ => ((D.U s).norm_map v).le)
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [D.zero, sub_zero, Real.norm_eq_abs] using h

variable [CompleteSpace E]

/-- The overlap changes by at most the observation time multiplied by
the generator norm of the trial vector and the norm of the probe. -/
theorem mean_drift (hv : HasDerivAt (fun t => D.U t A) v 0)
    (x : E) (hT : 0 < T) :
    ‖⟪A, D.mean 0 T x⟫_ℂ - ⟪A,x⟫_ℂ‖ ≤ ‖v‖ * T * ‖x‖ := by
  have h (t : ℝ) (ht : t ∈ Set.uIoc 0 T) :
      ‖⟪A,D.U t x⟫_ℂ - ⟪A,x⟫_ℂ‖ ≤ ‖v‖ * T * ‖x‖ := by
    rw [Set.uIoc_of_le hT.le] at ht
    rw [← (D.U t).inner_map_map A x, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right ((drift hv t).trans
      (mul_le_mul_of_nonneg_left ((abs_of_pos ht.1).trans_le ht.2) (norm_nonneg _)))
      (norm_nonneg _)
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [intervalIntegral.integral_sub
    ((continuous_const.inner (𝕜 := ℂ) (D.continuous x)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, abs_of_pos hT] at hu
  rw [D.mean_inner, sub_zero, ← inv_smul_smul₀ hT.ne' ⟪A,x⟫_ℂ, ← smul_sub, norm_smul,
    norm_inv, Real.norm_eq_abs, abs_of_pos hT, inv_mul_le_iff₀ hT, mul_comm T]
  exact hu

/-- A quantitative lower bound that allows a signed or complex overlap. -/
theorem slow_mean (hv : HasDerivAt (fun t => D.U t A) v 0) (hT : 0 < T)
    (hf : 0 < f) (hR : 0 < R) (ha : ‖A‖^2 ≤ R)
    (ho : f ≤ ‖⟪A,x⟫_ℂ‖) (he : ‖v‖ * T * ‖x‖ ≤ f / 2) :
    f^2 / (4 * R) ≤ ‖D.mean 0 T x‖^2 := by
  have hd := (mean_drift hv x hT).trans he
  rw [norm_sub_rev] at hd
  have ht := norm_le_norm_sub_add ⟪A,x⟫_ℂ ⟪A,D.mean 0 T x⟫_ℂ
  have hs : f / 2 ≤ ‖A‖ * ‖D.mean 0 T x‖ :=
    le_trans (by linarith : f / 2 ≤ ‖⟪A,D.mean 0 T x⟫_ℂ‖) (norm_inner_le_norm _ _)
  have hq := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow] at hq
  rw [div_le_iff₀ (by positivity)]
  linarith [hq.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg ‖D.mean 0 T x‖))]

end Dynamics

end Mbl.Limits
