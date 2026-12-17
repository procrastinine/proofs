import Kpz.YangianCorrected.Truncate
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Sqrt

/-!
# A common order of truncation for fusion

At register size `s` keep `(p+1) (1+⌊log₂ s⌋)` terms. This suffices
for an error of order `s⁻ᵖ` in a formal identity between bounded analytic
matrices on a disc of twice the radius. It also allows perturbations of
size `√s` in each doublet.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Filter Topology Asymptotics Metric

def order (p s : ℕ) := (Nat.log 2 s + 1) * (p+1)

theorem order_pos (p s : ℕ) : 0 < order p s := by unfold order; positivity

theorem pow_le_order (p s : ℕ) : (s:ℝ)^p ≤ (2:ℝ)^(order p s) := by
  have hs : (s : ℝ) ≤ (2:ℝ)^(Nat.log 2 s + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  exact (pow_le_pow_left₀ (by positivity) hs p).trans (by
    rw [← pow_mul]
    unfold order
    gcongr <;> norm_num)

private theorem eventual_square (p : ℕ) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, (C * (order p s : ℝ)^4)^2 ≤ s := by
  have ht : Tendsto (fun s : ℕ => Nat.log 2 s + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (2^n)] with s hs
    exact (Nat.le_log_of_pow_le (by decide) hs).trans (Nat.le_succ _)
  let K := 2 * C^2 * ((p:ℝ)+1)^8
  have hv := ((tendsto_pow_const_div_const_pow_of_one_lt 8
    (by norm_num : (1:ℝ) < 2)).const_mul K).comp ht
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with s hs h₀
  let n := Nat.log 2 s + 1
  change K * ((n:ℝ)^8 / 2^n) < 1 at hs
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hs
  have he : (2:ℝ)^n ≤ (s:ℝ) * 2 := by
    unfold n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_self 2 h₀.ne') (by norm_num)
  have hw : (order p s : ℝ) = (n:ℝ) * ((p:ℝ)+1) := by
    change ((n * (p+1) : ℕ) : ℝ) = _
    push_cast
    rfl
  rw [hw]
  unfold K at hs
  linarith only [hs,he]

theorem eventual_admissible {D : ℝ} (hD : 1 ≤ D) (p : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ x : ℂ, ‖x‖ ≤ 2 / s →
      admissible D (Real.sqrt s) (order p s) x := by
  filter_upwards [eventual_square p (4*D), eventually_gt_atTop 0] with s hs h₀ x hx
  have hd := zero_le_one.trans hD
  have hw : 4*D*(order p s : ℝ)^4 ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le hs
  have hh := mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg s)
  rw [Real.mul_self_sqrt (by positivity)] at hh
  unfold admissible
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [hh]

/-- For an analytic defect it suffices that the formal identity
holds to order `order p s`. The bound on the disc need not decrease with
the size of the register. -/
theorem small_defect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {b C : ℝ} (hb : 0 < b) (hc : 0 ≤ C) {p s : ℕ} (hs : 0 < s)
    (hd : DifferentiableOn ℂ f (ball 0 b)) (h₀ : f 0 = 0)
    (hu : ∀ a : ℂ, ‖a‖ < b → ‖f a‖ ≤ C)
    (ho : f =o[𝓝 0] (fun a : ℂ => ‖a‖ ^ order p s))
    {a : ℂ} (ha : ‖a‖ ≤ b / 2) : ‖f a‖ ≤ C / (s:ℝ)^p := by
  have hm : Set.MapsTo f (ball (0:ℂ) b) (closedBall (f 0) C) := by
    simp only [h₀,Set.MapsTo,mem_ball,mem_closedBall,dist_zero_right]
    exact hu
  have hz : a ∈ ball (0:ℂ) b := by
    rw [mem_ball,dist_zero_right]
    linarith
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hm
    (n:=order p s) (by simpa only [h₀, sub_zero] using ho) hz
  rw [h₀,dist_zero_right,dist_zero_right] at he
  apply he.trans
  calc
    _ ≤ C * ((2:ℝ)⁻¹)^(order p s + 1) := by
      gcongr
      rw [div_le_iff₀ hb]
      linarith
    _ ≤ _ := by
      rw [inv_pow, ← div_eq_mul_inv]
      have h₂ := (pow_le_order p s).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ _))
      exact div_le_div_of_nonneg_left hc (by positivity) h₂

end Doublet
end Kpz.Yangian.Corrected
