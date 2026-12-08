import Kpz.Transport.CurrentIntegral
import Kpz.Transport.BondTail

/-! The correlation of two local currents must be negative at arbitrarily late times. -/
noncomputable section
open Real Filter Topology Set Matrix
namespace Kpz.Transport

open Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

theorem bond_unbounded_sublinear (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    Tendsto (bondVariance q) atTop atTop ∧ Tendsto (fun t : ℝ => bondVariance q t / t) atTop (𝓝 0) := by
  obtain ⟨l,U,B,T,hl,hU,hB,_,H⟩ := bond_growth_log d hd
  have bounds : ∀ᶠ t : ℝ in atTop, l*exp ((2/3)*log t - B*Phi (log t)) ≤ bondVariance q t ∧
      bondVariance q t ≤ U*exp ((2/3)*log t+B*Phi (log t)) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop T, eventually_gt_atTop (0:ℝ)] with t hT htp
    simpa [exp_log htp] using H q hH h0 ht (log t) hT
  constructor
  · exact tendsto_atTop_mono' _ (bounds.mono fun _ h => h.1)
      (((tendsto_exp_growth (by norm_num : 0 < (2/3:ℝ)) B).comp tendsto_log_atTop).const_mul_atTop hl)
  · have hu := ((tendsto_exp_loss (by norm_num : 0 < (1/3:ℝ)) B).comp tendsto_log_atTop).const_mul U
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds) (show Tendsto (fun t : ℝ => U*exp (-(1/3)*log t+B*Phi (log t))) atTop (𝓝 0) by simpa [Function.comp_def] using hu)
    · filter_upwards [bounds, eventually_gt_atTop (0:ℝ)] with t h htp
      exact div_nonneg (le_trans (by positivity) h.1) htp.le
    · filter_upwards [bounds, eventually_gt_atTop (0:ℝ)] with t h htp
      apply (div_le_iff₀ htp).mpr
      refine h.2.trans_eq ?_
      change U*exp (2/3*log t+B*Phi (log t)) = U*exp (-(1/3)*log t+B*Phi (log t))*t
      conv_rhs => arg 2; rw [← exp_log htp]
      rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma sublinear_nonconvex {f : ℝ → ℝ} (hu : Tendsto f atTop atTop)
    (hs : Tendsto (fun t : ℝ => f t/t) atTop (𝓝 0)) (a : ℝ) : ¬ConvexOn ℝ (Ici a) f := by
  intro hconv
  obtain ⟨b,hb,hf⟩ := ((eventually_gt_atTop a).and (hu.eventually_gt_atTop (f a))).exists
  have slopePos : 0 < (f b-f a)/(b-a) := div_pos (sub_pos.mpr hf) (sub_pos.mpr hb)
  have H := (hs.sub (tendsto_id.const_div_atTop (f a))).div
      (tendsto_const_nhds.sub (tendsto_id.const_div_atTop a)) (by norm_num : (1:ℝ)-0 ≠ 0)
  have hlim : Tendsto (fun y => (f y-f a)/(y-a)) atTop (𝓝 0) := by
    apply (show Tendsto (fun y : ℝ => (f y/y-f a/y)/(1-a/y)) atTop (𝓝 0) by simpa [Pi.div_def,Pi.sub_def] using H).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop a] with y hy hay
    field_simp
  obtain ⟨y,hy,hyf⟩ := ((eventually_gt_atTop b).and (hlim.eventually_lt_const slopePos)).exists
  exact hyf.not_ge (hconv.secant_mono (le_refl a) hb.le (hb.trans hy).le hb.ne' (hb.trans hy).ne' hy.le)

end Kpz.Transport

namespace Kpz.Main

open Kpz.CurrentBound
open Kpz.Transport Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- For every bond separation and every start time, a later local current correlation is negative. -/
theorem late_current_sign (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (m : ℤ) (T : ℝ) :
    ∃ s ≥ T, currentCorrelation q m s < 0 := by
  obtain ⟨hInf,hsub⟩ := bond_unbounded_sublinear hd hH h0 ht
  have bounds (t : ℝ) : bondVariance q t-2*|(m:ℝ)| ≤ cutCov q t m ∧ cutCov q t m ≤ bondVariance q t :=
    cut_covariance_bounds hH h0 ht t m
  have hlow : Tendsto (fun t : ℝ => bondVariance q t-2*|(m:ℝ)|) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    filter_upwards [hInf.eventually_ge_atTop (c+2*|(m:ℝ)|)] with t h
    linarith
  have hgu := tendsto_atTop_mono' (f₁ := fun t : ℝ => bondVariance q t-2*|(m:ℝ)|)
      _ (Eventually.of_forall fun t => (bounds t).1) hlow
  have hgs : Tendsto (fun t : ℝ => cutCov q t m/t) atTop (𝓝 0) := by
    have h := hsub.sub (tendsto_id.const_div_atTop (2*|(m:ℝ)|))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h) hsub
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
      rw [← sub_div]; exact div_le_div_of_nonneg_right (bounds t).1 ht'.le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
      exact div_le_div_of_nonneg_right (bounds t).2 ht'.le
  by_contra! hn
  apply sublinear_nonconvex hgu hgs T
  apply convexOn_of_deriv2_nonneg (convex_Ici T)
    (fun t _ => (hasDerivAt_cutCov (q:=q) m t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_cutCov (q:=q) m t).differentiableAt.differentiableWithinAt)
    (fun t _ => (hasDerivAt_cutCov_deriv (q:=q) m t).differentiableAt.differentiableWithinAt)
  intro t ht'
  change 0 ≤ deriv (deriv (cutCov q · m)) t
  rw [(hasDerivAt_cutCov_deriv m t).deriv]
  exact mul_nonneg (div_nonneg (by norm_num) (chi_pos hH h0).le) (hn t (interior_subset ht'))

end Kpz.Main
