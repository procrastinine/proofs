module

public import Mbl.Heisenberg.Annealed
public import Mbl.Heisenberg.Locality.Moment

/-!
# From finite insulating intervals to the infinite-line transport bound

All time and volume limits in this file concern the disordered
Heisenberg chain with the uniform distribution on [-1,1].
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open MeasureTheory Filter Finset
open scoped Topology

/-- The signed second moment of the infinite-volume spin profile. -/
def secondMoment (W t : ℝ) := ∑' r : ℤ, (r:ℝ)^2 * spinProfile W r t

theorem secondMoment_nonneg (W t : ℝ) : 0 ≤ secondMoment W t := by
  exact ge_of_tendsto (moment_tendsto W t) (Eventually.of_forall fun n =>
    integral_nonneg (fun ω => finiteMoment_nonneg _ _ W ω t))

variable {W b g C ζ ε : ℝ} {l l₀ : ℕ}

theorem BlockEstimate.line (hl : 0 < l) (hb : 0 < b) (he : 0 ≤ ε)
    (h : BlockEstimate W l (Real.exp (-b*l)) (ε * Real.exp (-(l:ℝ)))) (t : ℝ) :
    secondMoment W t ≤ 240 * cubicBudget * (cost l b ε t)^3 := by
  apply le_of_tendsto (moment_tendsto W t)
  exact Eventually.of_forall fun n => h.finite hl hb he _ _ t (integrable_finiteMoment (box n) W t)

/-- The first conclusion of Theorem 1.1, with all times on the line and
absolute convergence of the signed sum. -/
def SpreadingBound (W ζ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ,
    Summable (fun r : ℤ => (r:ℝ)^2 * spinProfile W r t) ∧
    0 ≤ secondMoment W t ∧ secondMoment W t ≤ D * (1+|t|)^ζ

/-- A cubic moment of the search radius is enough for the signed
second moment. The factor three in the admissible exponent comes from
using the overlap estimate instead of cutting the chain into segments. -/
theorem IntervalBounds.spreading (h : IntervalBounds W b g C l₀) (hl : 0 < l₀)
    (hb : 0 < b) (hg : 0 < g) (hC : 0 ≤ C) (hz : 3*b/(g+b) < ζ) :
    SpreadingBound W ζ := by
  have ha : b/(g+b) < ζ/3 := by linarith [show 3*b/(g+b) = 3*(b/(g+b)) by ring]
  have hz' : 0 < ζ/3 := lt_trans (by positivity : 0 < b/(g+b)) ha
  obtain ⟨K,hK,hsel⟩ := Mbl.Limits.CutScale.select hg hb hC ha l₀
  have := cubicBudget_pos
  refine ⟨240 * cubicBudget * (K*(1+1) + 1)^3, by positivity, fun t =>
    ⟨summable_moment W t,secondMoment_nonneg W t,?_⟩⟩
  obtain ⟨l,hl',ht⟩ := hsel (d := fun l => (l:ℝ)^2 * Real.exp (b*l)) (Y := 1)
    zero_le_one (fun _ _ => by rw [one_mul]) t
  have hm : BlockEstimate W l (Real.exp (-b*l))
      (C * Real.exp (-g*l) * Real.exp (-(l:ℝ))) := by
    rw [mul_assoc, ← Real.exp_add, show -g*l + -(l:ℝ) = -(g+1)*l by ring]
    exact h l hl'
  refine (hm.line (hl.trans_le hl') hb (by positivity) t).trans ?_
  have hc : cost l b (C * Real.exp (-g*l)) t ≤ (K*(1+1)+1)*(1+|t|)^(ζ/3) := by
    unfold cost
    linarith [Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg t)) hz'.le]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cost_pos _ _ _ (by positivity)).le hc 3) (by positivity)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 < 1+|t|).le,
    show ζ/3 * (↑(3:ℕ) : ℝ) = ζ by norm_num, mul_assoc (240*cubicBudget)]

/-- Sublinear growth excludes every strictly positive diffusion constant. -/
theorem SpreadingBound.sublinear (h : SpreadingBound W ζ) (hz : ζ < 1) :
    Tendsto (fun t => secondMoment W t / (1 + |t|)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h
  have ht : Tendsto (fun t : ℝ => 1+|t|) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℝ => t) ?_ tendsto_id
    intro t
    linarith [le_abs_self t]
  have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hz)).comp ht
  have hu := hp.const_mul C
  rw [mul_zero] at hu
  refine squeeze_zero (fun t => div_nonneg (secondMoment_nonneg _ _) (by positivity))
    (fun t => ?_) hu
  change secondMoment W t / (1 + |t|) ≤ C * (1+|t|)^(-(1-ζ))
  rw [neg_sub,Real.rpow_sub_one (by positivity : 1+|t| ≠ 0), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc t).2.2 (by positivity)

end Mbl.Heisenberg
