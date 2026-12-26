import Kpz.ModeExclusion.AiryUnit

/-!
# Reflections of stationary height increments

Reversing the spatial direction sends the unit interval starting at
x to the one starting at −x−1, with the opposite sign. In the spatial
sum this interchanges the two block indices.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}


section

variable {Υ : Type*} [MeasurableSpace Υ] {ν : Measure Υ} {Z : Process Υ}

def reversed (Z : Process Υ) : Process Υ := fun t x => -Z t (-x-1)

lemma Stationary.reversed_pair (h : Stationary ν Z 1) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    IdentDistrib (reversed Z t x - reversed Z 0 y) (-(change Z t (-(x-y)))) ν ν := by
  have he := (h.translate t ht (-x-1) (-y-1)).symm.neg
  rw [show -x-1-(-y-1) = -(x-y) by ring,neg_sub] at he
  rw [reversed,reversed,neg_sub_neg]
  exact he

lemma Stationary.reverse (h : Stationary ν Z 1) : Stationary ν (reversed Z) 1 := by
  constructor
  · intro t ht
    have hu := h.white t ht
    constructor
    · intro x
      simpa only [reversed,neg_zero] using gaussianReal_neg (hu.marginal (-x-1))
    · intro x y hxy
      apply IndepFun.neg_right
      apply IndepFun.neg_left
      exact hu.disjoint _ _ (by rw [sub_sub_sub_cancel_right,neg_sub_neg,abs_sub_comm]; exact hxy)
    · filter_upwards [hu.paths] with ω hw
      exact (hw.comp (show Continuous (fun x : ℝ => -x-1) by fun_prop)).neg
  · intro t ht x y
    have he := h.reversed_pair ht (x-y) 0
    rw [sub_zero] at he
    exact he.trans (h.reversed_pair ht x y).symm

lemma Stationary.reversed_spatial (h : Stationary ν Z 1) :
    spatial (statistic ν (change (reversed Z))) = spatial (statistic ν (change Z)) := by
  funext t N
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · simp [spatial]
  have he (x : ℝ) : statistic ν (change (reversed Z)) t x = statistic ν (change Z) t (-x) := by
    have hi := h.reversed_pair (show 0 < (t:ℝ) by exact_mod_cast ht) x 0
    rw [sub_zero] at hi
    refine (same_cumulant hi).trans ?_
    simp only [statistic,cumulant,raw,Pi.neg_apply,Even.neg_pow (by decide : Even 4),
      Even.neg_pow (by decide : Even 2)]
  simp only [spatial,grid,he,neg_sub]
  rw [sum_comm]

end

namespace Height

def oriented (H : ℝ → Ω → ℝ → ℝ) (a τ w : ℝ) (flip : Bool) : Process Ω :=
  if flip then reversed (slope H a τ (-w)) else slope H a τ w

omit [MeasurableSpace Ω] in
lemma oriented_reverse (H : ℝ → Ω → ℝ → ℝ) (a τ w t x : ℝ) (ω : Ω) :
    oriented H a τ w true t x ω =
      (Real.sqrt (2*a))⁻¹ *
        (H (τ*t) ω (-a*(x+1-w*t)) - H (τ*t) ω (-a*(x-w*t))) := by
  simp only [oriented,ite_true,reversed,slope,increment,Pi.neg_apply]
  rw [show a*(-x-1- -w*t) + a = -a*(x-w*t) by ring,
    show a*(-x-1- -w*t) = -a*(x+1-w*t) by ring]
  ring

omit [IsProbabilityMeasure μ] in
lemma Scaling.oriented_stationary (h : Scaling μ H) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (w : ℝ) (flip : Bool) : Stationary μ (oriented H a τ w flip) 1 := by
  cases flip
  · exact h.stationary ha hτ w
  · exact (h.stationary ha hτ (-w)).reverse

lemma AiryTransition.oriented_upper {K : Ω → ℝ → ℝ → ℝ} (hk : AiryTransition μ H K)
    (h : Scaling μ H) (hac : LocalAC μ H) {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (w : ℝ) (flip : Bool) :
    UpperZero (spatial (statistic μ (change (oriented H a τ w flip)))) := by
  cases flip
  · exact (hk.growth h hac ha hτ w).upper
  · rw [oriented,ite_eq_left rfl,(h.stationary ha hτ (-w)).reversed_spatial]
    exact (hk.growth h hac ha hτ (-w)).upper

end Height

end Kpz.ModeExclusion
