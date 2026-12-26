import Kpz.ThermalTransport.Switched

/-!
# How soon the asymptotic second moment can be reached

Let the long-time second moment be asymptotic to a positive constant
times time to the power four thirds. The sum rule gives a time scale
below which only a small fraction of that prediction can be reached.
A single failure of the lower bound at a given time excludes every
earlier starting time.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

variable {X : Spectrum} {β J a t θ : ℝ}

/-- Here `J` already includes the division by susceptibility. -/
def scale (β a J : ℝ) := (β*a/J)^(3/2:ℝ)

lemma scale_pos (hb : 0 < β) (ha : 0 < a) (hj : 0 < J) : 0 < scale β a J := by
  unfold scale
  positivity

lemma scale_cancel (hb : 0 < β) (ha : 0 < a) (hj : 0 < J) (ht : 0 < t) :
    J * (t^2/β) / (a*t^(4/3:ℝ)) = (t/scale β a J)^(2/3:ℝ) := by
  have he : t^2 = t^(4/3:ℝ) * t^(2/3:ℝ) := by
    rw [← Real.rpow_add ht,show (4/3:ℝ)+2/3=2 by norm_num,Real.rpow_two]
  rw [Real.div_rpow ht.le (scale_pos hb ha hj).le,scale,← Real.rpow_mul (by positivity),
    show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,he]
  field_simp

lemma Bounded.static_ratio (h : Bounded X β J) (hb : 0 < β) (ha : 0 < a)
    (hj : 0 < J) (ht : 0 < t) (k : ℝ) :
    switched X β k t/(a*t^(4/3:ℝ)) ≤ (t/scale β a J)^(2/3:ℝ) :=
  (div_le_div_of_nonneg_right (h.switched_bound hb k t) (by positivity)).trans_eq
    (scale_cancel hb ha hj ht)

theorem Bounded.ratio (h : Bounded X β J) (hb : 0 < β) (ha : 0 < a)
    (hj : 0 < J) (ht : 0 < t) (k : ℝ) :
    X.variance k t/(a*t^(4/3:ℝ)) ≤
      (t/scale β a J)^(2/3:ℝ)*(1 + min (β/t) (β^2/(3*t^2))) := by
  have he : t^2/β * min (β/t) (β^2/(3*t^2)) = min t (β/3) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  have hu : X.variance k t ≤ J * (t^2/β) * (1 + min (β/t) (β^2/(3*t^2))) := by
    rw [mul_add,mul_one,mul_assoc J,he]
    linarith [h.switched_bound hb k t,h.comparison hb.le ht.le k]
  rw [← scale_cancel hb ha hj ht,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hu (by positivity)

def startingTimes (f : ℝ → ℝ) (a θ : ℝ) : Set ℝ :=
  {s | 0 < s ∧ ∀ t, s ≤ t → θ*a*t^(4/3:ℝ) ≤ f t}

def delay (f : ℝ → ℝ) (a θ : ℝ) := sInf (startingTimes f a θ)

lemma finite {f : ℝ → ℝ} (ha : 0 < a) (hθ : θ < 1)
    (hl : Tendsto (fun t : ℝ => f t/t^(4/3:ℝ)) atTop (𝓝 a)) :
    (startingTimes f a θ).Nonempty := by
  have hh : θ*a < a := mul_lt_of_lt_one_left ha hθ
  obtain ⟨s,hs⟩ := eventually_atTop.1 (hl.eventually (lt_mem_nhds hh))
  refine ⟨max s 1,lt_max_of_lt_right one_pos,fun t ht => ?_⟩
  have hp := one_pos.trans_le ((le_max_right s 1).trans ht)
  exact (le_div_iff₀ (by positivity)).mp (hs t ((le_max_left _ _).trans ht)).le

lemma lower {f : ℝ → ℝ} (ha : 0 < a) (ht : 0 < t) (hn : (startingTimes f a θ).Nonempty)
    (h : f t/(a*t^(4/3:ℝ)) < θ) : t ≤ delay f a θ := by
  rw [div_lt_iff₀ (by positivity),← mul_assoc] at h
  exact le_csInf hn fun s hs => le_of_not_gt fun e => h.not_ge (hs.2 t e.le)

theorem Bounded.obstruction {f : ℝ → ℝ} (h : Bounded X β J) (hb : 0 < β)
    (ha : 0 < a) (hj : 0 < J) (hf : ∀ u, f u = X.variance 0 u)
    (hn : (startingTimes f a θ).Nonempty) {c : ℝ} (hc : 0 < c)
    (he : c^(2/3:ℝ) * (1+β/(c*scale β a J)) < θ) :
    c*scale β a J ≤ delay f a θ := by
  have hp := scale_pos hb ha hj
  have ht := mul_pos hc hp
  refine lower ha ht hn ?_
  rw [hf]
  refine (h.ratio hb ha hj ht 0).trans_lt ?_
  rw [mul_div_cancel_right₀ _ hp.ne']
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (min_le_left _ _)) (by positivity)) he

end Kpz.ThermalTransport.SumRule
