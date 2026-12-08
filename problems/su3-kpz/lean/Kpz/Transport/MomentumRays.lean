import Kpz.Transport.MomentumEarly
import Kpz.Transport.MomentsWindow

/-! Exact relaxation exponents along all subcritical momentum-time power laws. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private def ell (k : ℝ) := log (1/|k|)

private lemma ell_top : Tendsto ell (𝓝[≠] (0:ℝ)) atTop := by
  change Tendsto (fun k : ℝ => log (1/|k|)) _ _
  simpa only [Function.comp_def, one_div, log_inv, log_abs] using
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)

private lemma ray_time {k : ℝ} (hk : k ≠ 0) (r : ℝ) : |k|^(-r) = exp (r*ell k) := by
  rw [Real.rpow_def_of_pos (abs_pos.mpr hk)]; unfold ell; rw [one_div, log_inv]; congr 1; ring

private lemma ray_window (d : ℕ) {r C : ℝ} (hr : 0 < r) (hr' : r < 3/2) (hC : 0 ≤ C) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), Window d C k (r*ell k) := by
  let K := (4*((d:ℝ)+1)*sqrt 2*C)^3
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have loss := ((tendsto_exp_loss (by linarith : 0 < 3/2-r) (6*C)).comp ell_top).const_mul K
  have hl : ∀ᶠ k in 𝓝[≠] (0:ℝ), K*exp (-(3/2-r)*ell k+6*C*Phi (ell k)) < 1 :=
    loss.eventually (gt_mem_nhds (by simp))
  filter_upwards [hl, ell_top.eventually_ge_atTop 0, self_mem_nhdsWithin] with k h lpos hk
  rw [window_iff d hC]
  have hD : Dk k ≤ |k| := by nlinarith [Dk_nonneg k, abs_nonneg k, Dk_sq_le k, sq_abs k]
  have hx : (Dk k)^((3:ℝ)/2) ≤ exp (-(3/2)*ell k) :=
    (Real.rpow_le_rpow (Dk_nonneg _) hD (by norm_num)).trans_eq
      (by simpa using ray_time hk (-(3/2)))
  have hphi : Phi (r*ell k) ≤ 2*Phi (ell k) :=
    (Phi_mono (mul_nonneg hr.le lpos) (mul_le_mul_of_nonneg_right (by linarith) lpos)).trans
      (Phi_two_mul lpos)
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (exp_pos _)]
  calc _ ≤ K*exp (-(3/2)*ell k)*exp (6*C*Phi (ell k))*exp (r*ell k) := by
            apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hx hK) (Real.exp_le_exp.mpr
              (by nlinarith [mul_le_mul_of_nonneg_left hphi hC])) (exp_pos _).le (by positivity)
       _ = _ := by rw [mul_assoc K, mul_assoc K, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
       _ < 1 := h

private lemma ray_limit {r a C : ℝ} (hr : 0 < r) (ha : 0 < a) (hC : 0 < C)
    {f : ℝ → ℝ} (h : ∀ᶠ k in 𝓝[≠] (0:ℝ),
      a*Dk k^2*exp (4/3*(r*ell k)-2*C*Phi (r*ell k)) ≤ f k ∧
      f k ≤ C*Dk k^2*exp (4/3*(r*ell k)+C*Phi (r*ell k))) :
    Tendsto (fun k => log (f k / (k^2*|k|^(-r)))/log (1/|k|)) (𝓝[≠] (0:ℝ)) (𝓝 (r/3)) := by
  have hrL : Tendsto (fun k => r*ell k) (𝓝[≠] (0:ℝ)) atTop := ell_top.const_mul_atTop hr
  have hsmall : Tendsto (fun k => Phi (r*ell k)/ell k) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have H := (tendsto_Phi_div.comp hrL).mul_const r
    simpa only [Function.comp_def, div_mul_eq_mul_div, mul_zero, zero_mul] using
      (show Tendsto (fun k => Phi (r*ell k)/ell k) _ _ from
        H.congr (fun k => by simp only [Function.comp_apply]; field_simp))
  have conv (z D : ℝ) : Tendsto (fun k => log z/ell k + r/3 + D*(Phi (r*ell k)/ell k))
      (𝓝[≠] (0:ℝ)) (𝓝 (r/3)) := by
    have h0 : Tendsto (fun k => log z/ell k) (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
    simpa using (h0.add (tendsto_const_nhds (x:=r/3))).add (hsmall.const_mul D)
  have small : ∀ᶠ k in 𝓝[≠] (0:ℝ), |k| < 1 :=
    eventually_nhdsWithin_of_eventually_nhds ((continuous_abs.tendsto 0).eventually
      (gt_mem_nhds (by simp : |(0:ℝ)| < 1)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (conv (a/4) (-2*C)) (conv C C)
  all_goals filter_upwards [h, ell_top.eventually_gt_atTop 0, small, self_mem_nhdsWithin] with k H hL hsmall' hk
  all_goals
    have hk0 : k ≠ 0 := hk
    have hk2 := sq_pos_of_ne_zero hk0
    have hd0 := Dk_nonneg k
    have hd1 := Dk_sq_le k
    have hhalf : k^2/4 ≤ Dk k^2 := by
      have Hk := Dk_ge k (by linarith)
      have hcube := mul_le_mul_of_nonneg_left (show |k|^2 ≤ 1 by nlinarith [abs_nonneg k]) (abs_nonneg k)
      have hb : |k|/2 ≤ Dk k := by nlinarith
      have := pow_le_pow_left₀ (half_pos (abs_pos.mpr hk0)).le hb 2
      rw [div_pow, sq_abs] at this; nlinarith
    rw [ray_time hk0]
    change _ ≤ _ 
    have lower : (a/4)*exp (r/3*ell k-2*C*Phi (r*ell k)) ≤ f k/(k^2*exp (r*ell k)) := by
      rw [le_div_iff₀ (by positivity)]
      apply le_trans _ H.1
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf ha.le)
        (exp_pos (4/3*(r*ell k)-2*C*Phi (r*ell k))).le
      have he : exp (4/3*(r*ell k)-2*C*Phi (r*ell k)) =
          exp (r/3*ell k-2*C*Phi (r*ell k))*exp (r*ell k) := by rw [← exp_add]; congr 1; ring
      rw [he] at this ⊢; convert this using 1 <;> ring
    have upper : f k/(k^2*exp (r*ell k)) ≤ C*exp (r/3*ell k+C*Phi (r*ell k)) := by
      rw [div_le_iff₀ (by positivity)]
      apply H.2.trans
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hC.le)
        (exp_pos (4/3*(r*ell k)+C*Phi (r*ell k))).le
      have he : exp (4/3*(r*ell k)+C*Phi (r*ell k)) =
          exp (r/3*ell k+C*Phi (r*ell k))*exp (r*ell k) := by rw [← exp_add]; congr 1; ring
      rw [he] at this ⊢; convert this using 1 <;> ring
    have logform (z D : ℝ) (hz : 0 < z) : log (z*exp (r/3*ell k+D*Phi (r*ell k)))/ell k =
        log z/ell k+r/3+D*(Phi (r*ell k)/ell k) := by
      rw [log_mul hz.ne' (exp_pos _).ne', log_exp]; field_simp <;> ring
  · rw [← logform (a/4) (-2*C) (by positivity)]
    apply div_le_div_of_nonneg_right _ hL.le
    apply Real.log_le_log (by positivity)
    convert lower using 2 <;> ring
  · rw [← logform C C hC]
    apply div_le_div_of_nonneg_right _ hL.le
    exact Real.log_le_log (lt_of_lt_of_le (by positivity) lower) upper

/-- Both relaxation ratios have exponent `r/3` along `T = |k|^(-r)`, for `0<r<3/2`. -/
theorem momentum_ray_exponents (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r < 3/2) :
    Tendsto (fun k : ℝ => log (departure q k (|k|^(-r))/(k^2*|k|^(-r)))/log (1/|k|))
      (𝓝[≠] 0) (𝓝 (r/3)) ∧
    Tendsto (fun k : ℝ => log (averageDeparture q k (|k|^(-r))/(k^2*|k|^(-r)))/log (1/|k|))
      (𝓝[≠] 0) (𝓝 (r/3)) := by
  obtain ⟨a,b,C,ha,hb,hC,H⟩ := momentum_early_relaxation hd
  have hC0 := zero_lt_one.trans_le hC
  have large := (ell_top.const_mul_atTop hr).eventually_ge_atTop (1+log 2)
  have hlog : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  constructor
  · apply ray_limit hr ha hC0
    filter_upwards [ray_window d hr hr' hC0.le, large, self_mem_nhdsWithin] with k hw hl hk
    rw [ray_time hk]
    exact (H q hH h0 htr k _ (by linarith) hw).1
  · apply ray_limit hr hb hC0
    filter_upwards [ray_window d hr hr' hC0.le, large, self_mem_nhdsWithin] with k hw hl hk
    rw [ray_time hk]
    exact (H q hH h0 htr k _ (by linarith) hw).2 hl

end Kpz.Transport
