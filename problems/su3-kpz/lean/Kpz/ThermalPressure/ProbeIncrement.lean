import Kpz.ThermalPressure.ProbeAxis

/-!
# The error from replacing a real lift by its sine
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F : Ω → ℂ → ℂ} {t T B K L : ℝ} {z : ℂ}

open Angle


open PhaseEnergy

namespace RegularRow
attribute [local irreducible] stripPhase

lemma gradient (h : RegularRow μ F) (Z : Jet.Test Ω) (x : ℝ)
    (hg : SquareBound μ (fun w => 1-F w x) B)
    (hk : SquareBound μ (fun w => deriv (stripPhase (F w)) x) K) :
    ‖deriv (axisError μ Z F) x‖ ≤ B*K := by
  have hv := h.differentiate Z x
  obtain ⟨hi,he⟩ := hg.product hk
  rw [hv.deriv,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_integral_le_of_norm_le hi (.of_forall fun w => ?_)).trans he)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (Z.bound _)

lemma gradient_global (h : RegularRow μ F) (Z : Jet.Test Ω) (x : ℝ)
    (he : PhaseEnergy μ F T B) (ht : 0 ≤ T) :
    ‖deriv (axisError μ Z F) x‖ ≤ 2*PhaseEnergy.slope μ B := by
  obtain ⟨hi,hg⟩ := he.derivative ht (z:=x) (by simp)
  simp only [sub_zero,div_one] at hg
  rw [(h.differentiate Z x).deriv,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans
    ((norm_integral_le_of_norm_le (hi.const_mul 2) (.of_forall fun w => ?_)).trans ?_)
  · rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (by positivity) (Z.bound _)).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans_eq
      (by rw [norm_one,real_unit (h.path w)];norm_num)) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hg (by norm_num)

/-- For distant rapidities the global first moment suffices. The second
moment estimate is only needed up to the specified rapidity cutoff. -/
lemma increment (h : RegularRow μ F) (Z : Jet.Test Ω) (he : PhaseEnergy μ F T B)
    (ht : 0 ≤ T) {s D R : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ R)
    (hR : 2*PhaseEnergy.slope μ B ≤ D^2*R^3)
    (hg : ∀ y : ℝ, s+|y| ≤ R →
      SquareBound μ (fun w => 1-F w y) (D*s*(s+|y|)))
    (hk : ∀ y : ℝ, s+|y| ≤ R →
      SquareBound μ (fun w => deriv (stripPhase (F w)) y) (D*(s+|y|)^2/s)) (x : ℝ) :
    |axisError μ Z F x - axisError μ Z F 0| ≤ D^2*(s+|x|)^4 := by
  have hp := zero_lt_one.trans_le hs
  have hq (y : ℝ) (hy : y ∈ Icc (-|x|) |x|) :
      ‖deriv (axisError μ Z F) y‖ ≤ D^2*(s+|x|)^3 := by
    have hu := abs_le.mpr hy
    by_cases hv : s+|y| ≤ R
    · refine (h.gradient Z y (hg y hv) (hk y hv)).trans ?_
      calc
        _ = D^2*(s+|y|)^3 := by field_simp
        _ ≤ _ := by gcongr
    · exact ((h.gradient_global Z y he ht).trans hR).trans
        (by gcongr; linarith)
  have h₀ : (0:ℝ) ∈ Icc (-|x|) |x| := by simp
  have hx : x ∈ Icc (-|x|) |x| := ⟨neg_abs_le x,le_abs_self x⟩
  have hh := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (h.differentiate Z y).differentiableAt) hq h₀ hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hh
  refine hh.trans ?_
  rw [pow_succ _ 3,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end RegularRow

end Kpz.ThermalPressure
