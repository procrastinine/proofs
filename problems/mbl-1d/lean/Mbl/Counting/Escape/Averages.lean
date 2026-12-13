module

public import Mbl.Counting.Correction
public import Mbl.LateTime.Window

/-!
# Changing the time window

An ordinary Cesàro limit of a continuous function is preserved by
triangular time averaging. The proof needs no rate for the original
convergence. It therefore also applies to off-diagonal transition
probabilities with no time-reversal symmetry.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter
open Mbl.LateTime (mean)
open scoped Topology

variable {f : ℝ → ℝ} {a : ℝ}

private theorem primitive_bound (hf : Continuous f) (hm : Tendsto (mean f) atTop (𝓝 a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, ∀ u > 0, |(∫ t in (0:ℝ)..u, f t) - u*a| ≤ B + δ*u := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hm δ hδ)
  have hc : Continuous (fun u : ℝ => (∫ t in (0:ℝ)..u, f t) - u*a) :=
    (intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) _).sub
      (continuous_id'.mul continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := s)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,fun u hu => ?_⟩
  rcases le_total u s with hus | hus
  · have h := hB u ⟨hu.le,hus⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left B 0).trans (le_add_of_nonneg_right (mul_nonneg hδ.le hu.le)))
  · have h := hs u hus
    rw [Real.dist_eq,mean,smul_eq_mul] at h
    have ht := mul_le_mul_of_nonneg_left h.le hu.le
    rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu,mul_sub,mul_inv_cancel_left₀ hu.ne'] at ht
    exact ht.trans ((mul_comm u δ).le.trans (le_add_of_nonneg_left (le_max_right B 0)))

private theorem window_error (hf : Continuous f) (T a : ℝ) (hT : 0 < T) :
    triangular f T - a =
      2/T^2 * ∫ u in (0:ℝ)..T, (∫ t in (0:ℝ)..u, f t) - u*a := by
  let F (u : ℝ) := ∫ t in (0:ℝ)..u, f t
  have hF (u : ℝ) : HasDerivAt F (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hF u).continuousAt
  have hp : ∫ t in (0:ℝ)..T, (T-t)*f t = ∫ u in (0:ℝ)..T, F u := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => T - t) (u' := fun _ => -1) (v := F) (v' := f)
      (fun x _ => (hasDerivAt_id' x).const_sub T) (fun x _ => hF x)
      intervalIntegrable_const (hf.intervalIntegrable 0 T)
    have h0 : F 0 = 0 := by simp [F]
    simpa only [sub_self,zero_mul,h0,mul_zero,sub_zero,neg_one_mul,
      intervalIntegral.integral_neg,zero_sub,neg_neg] using h
  have he (t : ℝ) : 2*(T-t)/T^2*f t = 2/T^2*((T-t)*f t) := by ring
  change triangular f T - a = 2/T^2 * ∫ u in (0:ℝ)..T, F u - u*a
  unfold triangular
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,hp,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ => u*a) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,integral_id]
  field_simp
  ring

/-- If uniform sampling from [0,T] has a limit, sampling with density
2(T−t)/T² has exactly the same limit. -/
theorem triangular_of_mean (hf : Continuous f) (hm : Tendsto (mean f) atTop (𝓝 a)) :
    Tendsto (triangular f) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hB⟩ := primitive_bound hf hm (half_pos hε)
  have ht : Tendsto (fun T : ℝ => 2*B/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_lt_const (half_pos hε)] with T hT h
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun u =>
    (∫ t in (0:ℝ)..u, f t) - u*a) (g := fun u => B+ε/2*u) hT.le
    (Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hB u hu.1)
    ((show Continuous (fun u : ℝ => B+ε/2*u) by fun_prop).intervalIntegrable _ _)
  rw [Real.norm_eq_abs,intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun u : ℝ => ε/2*u) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,integral_id] at hi
  rw [Real.dist_eq,window_error hf T a hT,abs_mul,abs_of_pos (by positivity : 0 < 2/T^2)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2/T^2)).trans_lt ?_
  have he : 2/T^2*((T-0)*B+ε/2*((T^2-0^2)/2)) = 2*B/T+ε/2 := by field_simp; ring
  rw [he]
  linarith

end Mbl.Counting.Escape
