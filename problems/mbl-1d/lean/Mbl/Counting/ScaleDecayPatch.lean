module

public import Mbl.Counting.ScaleDecayFilter
public import Mbl.Counting.ScaleDecaySchmidt

/-!
# Comparing transfer in a finite interval to a reference line

The characteristic functions need agree up to a small error only for
times and angles of size at most T. The exponential angle law takes
care of all larger angles. With time proportional to the length of a
clean interval this gives a bound on the mean Schmidt weight, uniform
in the exterior degrees of freedom.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open MeasureTheory Filter Real Mbl.Counting.EnergySchmidt

variable {T R ε : ℝ} {ρ σ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

/-- Only a bounded range of angles is needed. Outside it the difference
of two characteristic functions is at most two. -/
theorem test_compare (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hh : ∀ a : ℝ, |a| ≤ T → |(charFun ρ a).re - (charFun σ a).re| ≤ ε) :
    test ρ ≤ test σ + (ε + 2*exp (-T)) := by
  let S := {a : ℝ | T < |a|}
  have hm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hi : Integrable (S.indicator (1 : ℝ → ℝ)) angle :=
    (integrable_const (1:ℝ)).indicator hm
  have hj : Integrable (fun a => ε + 2*S.indicator (1 : ℝ → ℝ) a) angle :=
    (integrable_const ε).add (hi.const_mul 2)
  refine (integral_mono (re_integrable ρ) ((re_integrable σ).add hj)
    (fun a => ?_)).trans_eq ?_
  · simp only [Pi.add_apply]
    by_cases ha : |a| ≤ T
    · rw [Set.indicator_of_notMem (show a ∉ S from not_lt.mpr ha)]
      linarith [(abs_le.mp (hh a ha)).2]
    · rw [Set.indicator_of_mem (show a ∈ S from lt_of_not_ge ha), Pi.one_apply]
      have h₁ : |(charFun ρ a).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)
      have h₂ : |(charFun σ a).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)
      linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  · simp only [Pi.add_apply]
    rw [integral_add (re_integrable σ) hj, integral_add (integrable_const _) (hi.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_indicator_one hm,
      angle_tail hT, test]

variable {μ ν : ℝ → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)]
    [∀ t, IsProbabilityMeasure (ν t)]

/-- A comparison for the real parts of the characteristic functions
on a bounded time-angle rectangle. -/
def Close (X : QuasimodeBox) (ν : ℝ → Measure ℝ) (T ε : ℝ) : Prop :=
  ∀ t a : ℝ, |t| ≤ T → |a| ≤ T →
    |(charFun (X.law t : Measure ℝ) a).re - (charFun (ν t) a).re| ≤ ε

variable (hc : ∀ t a : ℝ, (charFun (ν t) a).re = (charFun (μ a) t).re)
    (hm : Measurable μ)

include hc hm

/-- The upper bound on the kernel from the reference line transfers to
a finite box with an additive cost independent of its dimension. -/
theorem finite_filter (X : QuasimodeBox) (hT : 0 < T) (hε : 0 ≤ ε)
    (hd : Close X ν T ε) (R : ℝ) :
    X.p T R ≤ (1+R^2) * (low μ (√T) + 4/T + (ε + 2*exp (-T))) := by
  let e := ε + 2*exp (-T)
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  refine le_trans ?_ (add_le_add (frequency_upper hm hT) le_rfl)
  rw [← test_frequency hc hT]
  change X.p T R / (1+R^2) ≤ triangular (fun t => test (ν t)) T + e
  rw [← Block.triangular_constant hT e, QuasimodeBox.p, triangular, triangular, triangular,
    ← intervalIntegral.integral_div]
  let w (t : ℝ) := 2*(T-t)/T^2
  have hw : Continuous w := by unfold w; fun_prop
  have hi : Continuous (fun t => w t * inRange X.P X.m X.H t R / (1+R^2)) :=
    (hw.mul (inRange_continuous _ _ _ _)).div_const _
  have he : IntervalIntegrable (fun t => 2*(T-t)/T^2 * e) volume 0 T :=
    (hw.mul (continuous_const (y := e))).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_add (test_integrable hc hT) he]
  refine intervalIntegral.integral_mono_on hT.le (hi.intervalIntegrable _ _)
    ((test_integrable hc hT).add he) (fun t ht => ?_)
  change w t * inRange X.P X.m X.H t R / (1+R^2) ≤ w t * test (ν t) + w t * e
  rw [mul_div_assoc, ← mul_add, ← X.law_inRange]
  have htt : |t| ≤ T := by rw [abs_of_nonneg ht.1]; exact ht.2
  exact mul_le_mul_of_nonneg_left
    ((transfer_le_test _ R).trans (test_compare hT.le hε fun a => hd t a htt))
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _))

variable {C c s₀ : ℝ} (h : Trade (low μ) C c s₀) (hC : 0 ≤ C) (hpos : 0 < c)
include h hC hpos

/-- The quantitative energy-transfer bound on the reference line. -/
theorem line :
    ∃ r : ℝ, 0 < r ∧ ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ,
      Escape.sampledReal ν T R ≤ (1+R^2) * (A * exp (-r * √(log T))) := by
  let q := C/(1+C)
  let D := max s₀ (4+1/c)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd : 0 ≤ D := le_max_of_le_right (by positivity)
  have hb := h.step hC hpos (fun t _ => low_bounds hm t)
  refine ⟨rate q 5, rate_pos hq' (by norm_num), prefactor q D 5, prefactor_pos hq' hd _,
    fun T hT R => (filter_bound hc hm (zero_lt_one.trans_le hT) R).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (comparison hq hq' hd (low_bounds hm 1).2 hb
    (low_antitone hm) (by norm_num) hT) (by positivity)

end Mbl.Counting.ScaleDecay
