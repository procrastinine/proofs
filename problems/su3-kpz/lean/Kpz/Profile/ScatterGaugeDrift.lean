import Kpz.Profile.ScatterGaugeCurrentKernel
import Kpz.Profile.ScatterOpticalRectangle
import Kpz.Profile.ScatterUniformCells

/-!
# Total weight of the infinitesimal translation

The rapidity moment is a total derivative in the remaining variable.
After the integral in width, summing the rectangular variance ratios
over all heights gives a unit translation moment in every dimension.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace Kpz.Profile.Gauge
open Scatter Scatter.Cell

variable {d : ℕ} [NeZero d] {C : Cutoff} {ε r s v : ℝ}

lemma cutoff_first (C : Cutoff) : ContDiff ℝ ∞ (deriv C.c) :=
  (contDiff_infty_iff_deriv.mp C.smooth).2

lemma cutoff_second (C : Cutoff) : ContDiff ℝ ∞ (deriv (deriv C.c)) :=
  (contDiff_infty_iff_deriv.mp (cutoff_first C)).2

lemma tilt_width (C : Cutoff) (d : ℕ) [NeZero d] :
    (∫ r in Icc (1/2:ℝ) 3, ∫ v, r^2*v*shape C d r v) = 6/d := by
  let f := fun r => r*deriv C.c r - 3*C.c r
  let g := fun r => r*deriv (deriv C.c) r - 2*deriv C.c r
  have hc := (cutoff_first C).continuous
  have hd := (cutoff_second C).continuous
  have hg : Continuous g := by unfold g;fun_prop
  have hf (r : ℝ) : HasDerivAt f (g r) r := by
    have h₁ := (C.smooth.differentiable (by simp) r).hasDerivAt
    have h₂ := ((cutoff_first C).differentiable (by simp) r).hasDerivAt
    exact (((hasDerivAt_id' r).mul h₂).sub (h₁.const_mul 3)).congr_deriv
      (by unfold g;ring)
  have hl : C.c =ᶠ[𝓝 (1/2:ℝ)] fun _ => 1 :=
    (gt_mem_nhds (by norm_num : (1/2:ℝ) < 1)).mono fun _ h => C.left _ (le_of_lt h)
  have hr : C.c =ᶠ[𝓝 (3:ℝ)] fun _ => 0 :=
    (lt_mem_nhds (by norm_num : (2:ℝ) < 3)).mono fun _ h => C.right _ (le_of_lt h)
  calc
    _ = ∫ r in Icc (1/2:ℝ) 3, 2/d * g r := by
      apply setIntegral_congr_fun measurableSet_Icc
      exact fun r hr => (tilt_integral (d := d) C (by linarith [hr.1] : 0 < r)).2
    _ = _ := by
      rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
        (by norm_num : (1/2:ℝ) ≤ 3),intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hf r) (hg.intervalIntegrable _ _)]
      simp only [f,hl.deriv_eq,hr.deriv_eq,hl.eq_of_nhds,hr.eq_of_nhds,deriv_const']
      ring

open Optical

omit [NeZero d] in
lemma sum_heights (hd : 2 ≤ d) :
    ∑ a : Fin (d-1), varianceRatio d (height a) = d/6 := by
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, ((i:ℝ)+1)*(d-(i+1:ℝ)) =
      k*(k+1:ℝ)*(3*d-2*k-1)/6 := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [Finset.sum_range_succ,h]
      push_cast
      ring
  have h₁ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (d:ℝ)^2-1 ≠ 0 := by nlinarith
  simp only [varianceRatio,height,Nat.cast_add,Nat.cast_one,←Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i:ℝ)+1)*(d-(i+1:ℝ))),hsum,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  field_simp
  ring

theorem tilt_normalization (C : Cutoff) (hd : 2 ≤ d) :
    (∑ a : Fin (d-1), varianceRatio d (height a) *
      (∫ r in Icc (1/2:ℝ) 3, ∫ v, r^2*v*shape C d r v)) = 1 := by
  rw [←Finset.sum_mul,tilt_width,sum_heights hd]
  field_simp

end Kpz.Profile.Gauge
