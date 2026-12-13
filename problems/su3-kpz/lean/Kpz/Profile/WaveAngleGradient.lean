module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Estimating an analytic lift from its imaginary part

The circle average of a divided difference is the derivative at the
centre. A conjugate analytic term of zero average cancels the real
part of the boundary values, leaving the first angular mode of the
imaginary part.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle


variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

lemma divided_difference (hR : 0 < R) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ sphere c R) :
    dslope f c z - conj ((z-c) * (f z - conj (f c)) / (R:ℂ)^2) =
      (f z - conj (f z)) / (z-c) := by
  have he : ‖z-c‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hne : z-c ≠ 0 := norm_pos_iff.mp (he.trans_gt hR)
  have hs : (z-c) * conj (z-c) = (R:ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he,Complex.ofReal_pow]
  have hr : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [dslope_of_ne _ (sub_ne_zero.mp hne),slope_def_field,map_div₀,map_mul,
    map_sub _ (f z),starRingEnd_self_apply,map_pow,Complex.conj_ofReal]
  field_simp
  linear_combination (f c - conj (f z)) * hs

lemma gradient (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hR : 0 < R) :
    ‖deriv f c‖ ≤ (2/R) * circleAverage (fun z => |(f z).im|) c R := by
  let g := fun z : ℂ => (z-c) * (f z - conj (f c)) / (R:ℂ)^2
  have hgc : AnalyticOnNhd ℂ g (closedBall c R) :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).mul
      (hf.sub analyticOnNhd_const)).div analyticOnNhd_const (fun _ _ => by
        exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne'))
  have ha (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h (closedBall c R)) :
      circleAverage h c R = h c := by
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hR]
    exact (hh.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  have hi : CircleIntegrable (dslope f c) c R :=
    ContinuousOn.circleIntegrable hR.le ((hf.dslope c).continuousOn.mono sphere_subset_closedBall)
  have hg : CircleIntegrable g c R :=
    ContinuousOn.circleIntegrable hR.le (hgc.continuousOn.mono sphere_subset_closedBall)
  let L := Complex.conjCLE.toContinuousLinearMap
  have hg' : CircleIntegrable (L ∘ g) c R :=
    ContinuousOn.circleIntegrable hR.le
      (L.continuous.comp_continuousOn (hgc.continuousOn.mono sphere_subset_closedBall))
  have he : circleAverage (dslope f c - L ∘ g) c R = deriv f c := by
    rw [circleAverage_sub hi hg',L.circleAverage_comp_comm hg,ha g hgc,ha _ (hf.dslope c),
      dslope_same]
    simp [g]
  rw [← he]
  refine norm_circleAverage_le_circleAverage_norm.trans_eq ?_
  rw [← smul_eq_mul,← circleAverage_fun_smul]
  refine circleAverage_congr_sphere ?_
  intro z hz
  rw [abs_of_pos hR] at hz
  change ‖dslope f c z - conj ((z-c) * (f z - conj (f c)) / (R:ℂ)^2)‖ = (2/R) * |(f z).im|
  have hi' : f z - conj (f z) = 2 * ((f z).im:ℂ) * Complex.I := by
    apply Complex.ext <;> simp
    ring
  rw [divided_difference hR f hz,norm_div,hi',norm_mul,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num,← dist_eq_norm,mem_sphere.mp hz]
  ring

end Kpz.Profile.Cut.Angle
