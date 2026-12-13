module

public import Mbl.Counting.PowerAngle

/-!
# Angular estimate for an enlarged interval

A comparison of the short-time cocycles on a bounded range of angles
suffices. Outside that range the two-sided exponential law controls the
error. Only the angular derivative in the smaller interval is needed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Power

open Matrix Finset MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator

open Real Filter ScaleDecay

/-- Weighted integral of a bounded quantity which improves for
angles in a central interval. -/
theorem angle_truncate {f : ℝ → ℝ} {u C ε : ℝ} (hu : 0 ≤ u)
    (hi : Integrable f angle) (he : 0 ≤ ε)
    (hc : ∀ a, |a| ≤ u → f a ≤ ε) (hb : ∀ a, f a ≤ C) :
    (∫ a, f a ∂angle) ≤ ε + C * exp (-u) := by
  let S := {a : ℝ | u < |a|}
  have hm : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have ht := (integrable_const (μ := angle) C).indicator hm
  have hh (a : ℝ) : f a ≤ ε + S.indicator (fun _ => C) a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      exact (hb a).trans (le_add_of_nonneg_left he)
    · rw [Set.indicator_of_notMem ha,add_zero]
      exact hc a (not_lt.mp ha)
  refine (integral_mono hi ((integrable_const ε).add ht) hh).trans_eq ?_
  rw [integral_add' (integrable_const ε) ht,integral_indicator hm,
    setIntegral_const,integral_const,probReal_univ,one_smul,smul_eq_mul,
    show angle.real S = _ from angle_tail hu,mul_comm]

variable {K : Type*} [Fintype K] [DecidableEq K]
    {M L R : Matrix K K ℂ} {F f g : ℝ → Matrix K K ℂ} {u ε h : ℝ}

/-- The rotation appearing in the change of interval can be canceled
before estimating the local approximation error. -/
theorem enlarged_distance (hm : M.IsHermitian) (R F f : Matrix K K ℂ) (a : ℝ) :
    ‖F - rotation M R a*f‖ = ‖propagator M a * F - propagator R a * f‖ := by
  have hu := propagator_unitary hm.isSelfAdjoint a
  have he : propagator M (-a) = star (propagator M a) := by
    rw [star_propagator hm.isSelfAdjoint,propagator,neg_smul,smul_neg]
  rw [← CStarRing.norm_mem_unitary_mul _ hu,mul_sub,rotation,he,← mul_assoc,
    ← mul_assoc,(Unitary.mem_iff.mp hu).2,one_mul]

private lemma rotation_continuous (M R : Matrix K K ℂ) : Continuous (rotation M R) := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)).mul
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

/-- The comparison of the two cocycles is needed only up to angle u. -/
theorem enlargement_error [Nonempty K] (hm : M.IsHermitian) (hr : R.IsHermitian)
    (hF : Continuous F) (hf : Continuous f) (hu : 0 ≤ u)
    (h₁ : ∀ a, hsSq (F a) ≤ 1) (h₂ : ∀ a, hsSq (f a) ≤ 1)
    (he : ∀ a, |a| ≤ u → ‖propagator M a * F a - propagator R a * f a‖ ≤ ε) :
    Integrable (fun a => hsSq (F a - rotation M R a * f a)) angle ∧
    (∫ a, hsSq (F a - rotation M R a * f a) ∂angle) ≤ ε^2 + 4 * exp (-u) := by
  have hb (a : ℝ) : hsSq (F a - rotation M R a * f a) ≤ 4 := by
    have hx := hsSq_sub_le (F a) (rotation M R a * f a)
    rw [hsSq_unitary_mul (rotation_unitary hm.isSelfAdjoint hr.isSelfAdjoint _)] at hx
    linarith only [hx,h₁ a,h₂ a]
  have hi : Integrable (fun a => hsSq (F a-rotation M R a*f a)) angle :=
    Integrable.of_bound (hs_continuous.comp (hF.sub
      ((rotation_continuous _ _).mul hf))).aestronglyMeasurable 4
      (Eventually.of_forall fun a => by
        rw [norm_of_nonneg (hsSq_nonneg _)]
        exact hb a)
  refine ⟨hi,angle_truncate hu hi (sq_nonneg _) ?_ hb⟩
  intro a ha
  refine (hsSq_le_sq_opNorm _).trans ?_
  rw [enlarged_distance hm]
  exact pow_le_pow_left₀ (norm_nonneg _) (he a ha) _

private theorem combine {e d p : ℝ → ℝ} {B C : ℝ}
    (he : Integrable e angle) (hd : Integrable d angle) (hp : Integrable p angle)
    (hn : ∀ a, 0 ≤ e a) (hh : |h| ≤ 1)
    (hpt : ∀ a, p a ≤ 4 * (e (a+h)+e a) + 4*d a + 8*h^2 * (B+a^2*C)) :
    (∫ a, p a ∂angle) ≤ 16 * (∫ a, e a ∂angle) +
      4 * (∫ a, d a ∂angle) + 8*h^2 * (B+2*C) := by
  have h₁ := integrable_shift he hh
  have h₂ := ((h₁.add he).const_mul 4)
  have h₃ := hd.const_mul 4
  have h₄ := (integrable_const B).add (integrable_second.mul_const C)
  have h₅ := h₄.const_mul (8*h^2)
  have h₆ := integral_mono hp ((h₂.add h₃).add h₅) hpt
  rw [integral_add' (h₂.add h₃) h₅,integral_add' h₂ h₃,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add' h₁ he,
    integral_add' (integrable_const B) (integrable_second.mul_const C),
    integral_mul_const,angle_second,integral_const,probReal_univ,one_smul] at h₆
  linarith only [h₆,angle_shift_le he hn hh]

/-- Explicit weighted angle comparison with a finite-size error, a
small-box derivative cost, and two local operator bounds. -/
theorem enlarged_angle [Nonempty K] (hm : M.IsHermitian) (hl : L.IsHermitian)
    (hr : R.IsHermitian) (hc : Commute L R)
    (hF : Continuous F) (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t)
    (hi : Integrable (fun a => hsSq (g a)) angle) (hu : 0 ≤ u) (hh : |h| ≤ 1)
    (h₁ : ∀ a, hsSq (F a) ≤ 1) (h₂ : ∀ a, hsSq (f a) ≤ 1)
    (he : ∀ a, |a| ≤ u → ‖propagator M a * F a - propagator R a * f a‖ ≤ ε) :
    (∫ a, hsSq (F (a+h)-propagator L (-h)*F a) ∂angle) ≤
      16 * (ε^2 + 4 * exp (-u)) + 12*h^2 * (∫ a, hsSq (g a) ∂angle) +
      8*h^2 * (‖M-(L+R)‖^2 + 2*‖M*L-L*M‖^2) := by
  have hf := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨hei,he'⟩ := enlargement_error hm hr hF hf hu h₁ h₂ he
  obtain ⟨hdi,hd'⟩ := angular_derivative hg hd hi hh
  have hp : Integrable (fun a => hsSq (F (a+h)-propagator L (-h)*F a)) angle := by
    refine Integrable.of_bound (hs_continuous.comp
      ((hF.comp (continuous_id'.add continuous_const)).sub (continuous_const.mul hF))).aestronglyMeasurable
      4 (Eventually.of_forall fun a => ?_)
    have hx := hsSq_sub_le (F (a+h)) (propagator L (-h)*F a)
    rw [hsSq_unitary_mul (propagator_unitary hl.isSelfAdjoint _)] at hx
    rw [norm_of_nonneg (hsSq_nonneg _)]
    linarith only [hx,h₁ (a+h),h₁ a]
  have ht := combine (B := ‖M-(L+R)‖^2) (C := ‖M*L-L*M‖^2) hei hdi hp
    (fun _ => hsSq_nonneg _) hh (fun a => angle_pointwise hm hl hr hc F f a h (h₂ a))
  linarith only [ht,he',hd']

end Mbl.Counting.Power
