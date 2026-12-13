module

public import Quench.Potts.Analytic.PickDisc
public import Quench.Potts.CentreSaturation

/-!
# Quantitative continuation from a line of positive values
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Set Metric

def recovers (K : ℝ) : Prop :=
  ∀ (f : ℂ → ℂ) (T : ℝ), 0 < T → f 0 ≠ 0 →
      AnalyticOnNhd ℂ f (closedBall 0 2) →
      (∀ z ∈ closedBall (0:ℂ) 2, ‖f z‖ ≤ exp T * ‖f 0‖) →
      (∀ z ∈ ball (-1:ℂ) (1/2), f z ≠ 0) →
      exp (-(K*T)) * ‖f 0‖ < ‖f (-1)‖

/-- On the unit disc the central value cannot be close to the maximum
if the function is tiny throughout a fixed arc. A zero-free disc at
the arc lets us use a single value there. -/
theorem disc_recovery : ∃ K : ℝ, 0 < K ∧ recovers K := by
  obtain ⟨k,hk⟩ := arc_bound (c := 0) (x := (-1:ℂ)) (by norm_num)
    (isOpen_ball (x := (-1:ℂ)) (ε := (1/2:ℝ)/4)) (mem_ball_self (by norm_num))
  rw [dist_zero_right,norm_neg,norm_one] at hk
  refine ⟨3*(2*k+1),by positivity,?_⟩
  intro f T ht hn hd hb hz
  let d := exp (-2*T) / ‖f 0‖
  have h0 := norm_pos_iff.mpr hn
  have hp : 0 < d := by unfold d;positivity
  let F := fun z => (d:ℂ)*f z
  have hf (z : ℂ) : ‖F z‖ = d*‖f z‖ := by
    unfold F
    rw [norm_mul,Complex.norm_of_nonneg hp.le]
  have hf₀ : ‖F 0‖ = exp (-2*T) := by rw [hf];unfold d;rw [div_mul_cancel₀ _ h0.ne']
  have hu (z : ℂ) (h : z ∈ closedBall (0:ℂ) 2) : ‖F z‖ < 1 := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (hb z h) hp.le).trans_lt ?_
    unfold d
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ h0.ne',← exp_add,exp_lt_one_iff]
    linarith
  have he : AnalyticOnNhd ℂ F (closedBall 0 2) :=
    fun _ h => analyticAt_const.mul (hd _ h)
  have hs : ball (-1:ℂ) (1/2) ⊆ closedBall (0:ℂ) 2 := by
    intro z h
    rw [mem_closedBall]
    have hv := dist_triangle z (-1:ℂ) 0
    rw [dist_zero_right (-1:ℂ),norm_neg,norm_one] at hv
    linarith [mem_ball.mp h]
  by_contra! h
  have hneg : ‖F (-1)‖ ≤ exp (-(3*((2*k+1)*T))) := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
    unfold d
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ h0.ne',← exp_add,exp_le_exp]
    linarith
  have ha : ∀ z ∈ ball (-1:ℂ) (1/2/4), ‖F z‖ ≤ exp (-((2*k+1)*T)) :=
    fun _ hw => Pick.analytic_decay (r := 1/2) (by norm_num) (he.mono hs)
      (fun w hw => mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (hz w hw))
      (fun w hw => hu w (hs hw)) hneg hw
  have hsub : closedBall (0:ℂ) 1 ⊆ closedBall (0:ℂ) 2 := closedBall_subset_closedBall (by norm_num)
  have hm := hk F _ (he.differentiableOn.mono hsub) (fun w hw => (hu w (hsub hw)).le) ha
  rw [hf₀,← exp_nat_mul,exp_le_exp] at hm
  linarith

end Quench.Potts.Pressure
end
