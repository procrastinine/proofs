module

public import Kpz.Profile.WaveStepTail

/-!
# An oscillatory estimate near a moving stationary point

For large z the phase p^(3/2) − zp has a stationary point at 4z²/9.
Where the absolute value of its slope is below z^(−1/2), the interval
has length at most 2√z. Its amplitude is bounded by 4/z. Away from
this interval the first-derivative estimate gives the same order.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {a b z w : ℝ}

lemma oscillatory_half_integrable (w a b : ℝ) :
    IntervalIntegrable (oscillatory (1/2) w) volume a b := by
  have h : Continuous (fun p => sin (phase w p)) := by
    unfold phase
    fun_prop (disch := norm_num)
  exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ)< -(1/2))).mul_continuousOn
    h.continuousOn

private lemma amplitude (w : ℝ) {p : ℝ} (hp : 0 < p) :
    ‖oscillatory (1/2) w p‖ ≤ (√p)⁻¹ := by
  rw [Real.norm_eq_abs,oscillatory,abs_mul,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,
    abs_of_nonneg (by positivity : 0 ≤ (√p)⁻¹)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

private lemma early (w : ℝ) (ha : 0 ≤ a) (ha' : a ≤ z⁻¹) :
    |∫ p in (0:ℝ)..a, oscillatory (1/2) w p| ≤ 2 / √z := by
  rw [← Real.norm_eq_abs]
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a)
    (by norm_num : (-1:ℝ) < -(1/2))
  refine (intervalIntegral.norm_integral_le_of_norm_le ha (.of_forall fun p hp => ?_) hi).trans ?_
  · rw [Real.rpow_neg hp.1.le,← Real.sqrt_eq_rpow]
    exact amplitude _ hp.1
  rw [integral_rpow (Or.inl (by norm_num)),show (-(1/2)+1:ℝ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_zero,sub_zero]
  have he := Real.sqrt_le_sqrt ha'
  rw [Real.sqrt_inv] at he
  rw [div_eq_mul_inv 2]
  linarith

private lemma root_control (hz : 4 ≤ z) : (√z)⁻¹ ≤ z/2 := by
  have hz' : 0 < z := by linarith
  have h : 1 ≤ √z := (Real.le_sqrt zero_le_one hz'.le).mpr (by linarith)
  exact (inv_le_one_of_one_le₀ h).trans (by linarith)

private lemma first_region (hz : 4 ≤ z) (hw : |w| = z)
    (ha : z⁻¹ ≤ a) (ha' : a ≤ z^2/16) :
    |∫ p in z⁻¹..a, oscillatory (1/2) w p| ≤ 10 / √z := by
  have hz' : 0 < z := by linarith
  have hδ : 0 < z/2 := by positivity
  have hs (p : ℝ) (hp : p ∈ Icc z⁻¹ a) : z/2 ≤ |slope w p| := by
    have h : √p ≤ z/4 := (Real.sqrt_le_left (by positivity)).mpr (by linarith [hp.2])
    have e := abs_sub (slope w p) (3/2 * √p)
    rw [slope,add_sub_cancel_left,hw,abs_of_nonneg (by positivity : 0 ≤ 3/2 * √p)] at e
    unfold slope
    linarith
  refine (oscillatory_bound (by norm_num : (0:ℝ) ≤ 1/2)
    (by positivity : 0 < z⁻¹) ha hδ w hs).trans_eq ?_
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,Real.sqrt_inv,inv_inv]
  field_simp
  nlinarith [Real.sq_sqrt hz'.le]

private lemma root_lower (hz : 0 < z) (ha : z^2/16 ≤ a) : (√a)⁻¹ ≤ 4/z := by
  have h : z/4 ≤ √a := (Real.le_sqrt (by positivity) (by nlinarith)).mpr (by linarith)
  rw [show 4/z = (z/4)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) h

private lemma far_region (hz : 0 < z) (ha : z^2/16 ≤ a) (hab : a ≤ b)
    (hs : ∀ p ∈ Icc a b, (√z)⁻¹ ≤ |slope w p|) :
    |∫ p in a..b, oscillatory (1/2) w p| ≤ 20/√z := by
  have ha' : 0 < a := (by positivity : 0 < z^2/16).trans_le ha
  refine (oscillatory_bound (by norm_num : (0:ℝ) ≤ 1/2) ha' hab
    (by positivity : 0 < (√z)⁻¹) w hs).trans ?_
  rw [Real.rpow_neg ha'.le,← Real.sqrt_eq_rpow,inv_inv]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_lower hz ha) (by norm_num : (0:ℝ) ≤ 5))
    (Real.sqrt_nonneg z)).trans_eq ?_
  field_simp
  nlinarith [Real.sq_sqrt hz.le]

private lemma stationary_region (hz : 0 < z) (ha : z^2/16 ≤ a) (hab : a ≤ b)
    (hl : b-a ≤ 2*√z) (w : ℝ) :
    |∫ p in a..b, oscillatory (1/2) w p| ≤ 8/√z := by
  rw [← Real.norm_eq_abs]
  have hs (p : ℝ) (hp : p ∈ uIoc a b) : ‖oscillatory (1/2) w p‖ ≤ 4/z := by
    rw [uIoc_of_le hab] at hp
    have h := ha.trans hp.1.le
    exact (amplitude w ((by positivity : 0 < z^2/16).trans_le h)).trans (root_lower hz h)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hs).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4/z)).trans_eq ?_
  field_simp
  nlinarith [Real.sq_sqrt hz.le]

private lemma accumulate {A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B)
    (hf : ∀ r, 0 ≤ r → r ≤ a → |∫ p in (0:ℝ)..r, oscillatory (1/2) w p| ≤ A)
    (hg : ∀ r, a ≤ r → r ≤ b → |∫ p in a..r, oscillatory (1/2) w p| ≤ B) :
    ∀ r, 0 ≤ r → r ≤ b → |∫ p in (0:ℝ)..r, oscillatory (1/2) w p| ≤ A + B := by
  intro r hr h
  rcases le_total r a with hh|hh
  · exact (hf r hr hh).trans (le_add_of_nonneg_right hb)
  rw [← intervalIntegral.integral_add_adjacent_intervals (oscillatory_half_integrable w 0 a)
    (oscillatory_half_integrable w a r)]
  exact (abs_add_le _ _).trans (add_le_add (hf a ha le_rfl) (hg r hh h))

theorem stationary_bound (hz : 4 ≤ z) (hw : |w| = z) {R : ℝ} (hR : 0 ≤ R) :
    |∫ p in (0:ℝ)..R, oscillatory (1/2) w p| ≤ 60 / √z := by
  have hz' : 0 < z := by linarith
  let δ := (√z)⁻¹
  let A := ((2/3)*(z-δ))^2
  let B := ((2/3)*(z+δ))^2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ z/2 := root_control hz
  have hA : z^2/16 ≤ A := by
    unfold A
    nlinarith [sq_nonneg z,mul_nonneg hz'.le (sub_nonneg.mpr hd'),sq_nonneg (z/2-δ)]
  have hAB : B-A ≤ 2*√z := by
    have he : z*δ = √z := by
      unfold δ
      field_simp
      exact (Real.sq_sqrt hz'.le).symm
    unfold B A
    nlinarith [Real.sqrt_nonneg z]
  have hf := accumulate (by positivity : 0 ≤ z⁻¹) (by positivity : 0 ≤ 10/√z)
    (fun r => early (z := z) w (a := r)) (fun r => first_region hz hw (a := r))
  have hg := accumulate (by positivity : 0 ≤ z^2/16) (by positivity : 0 ≤ 20/√z)
    hf (b := A) (fun r hr h => far_region hz' le_rfl hr (w := w) (fun p hp => by
      have h₁ : √p ≤ 2/3 * (z-δ) := (Real.sqrt_le_left (by linarith)).mpr (hp.2.trans h)
      have e := abs_sub (slope w p) (3/2 * √p)
      rw [slope,add_sub_cancel_left,hw,abs_of_nonneg (by positivity : 0 ≤ 3/2 * √p)] at e
      change δ ≤ _
      unfold slope
      linarith))
  have hh := accumulate (by unfold A; positivity : 0 ≤ A) (by positivity : 0 ≤ 8/√z)
    hg (b := B) (fun r hr h => stationary_region hz' hA hr (by linarith) w)
  have hB : z^2/16 ≤ B := by
    unfold B
    nlinarith [sq_nonneg z,mul_nonneg hz'.le hd.le,sq_nonneg δ]
  have hi := accumulate (by unfold B; positivity : 0 ≤ B) (by positivity : 0 ≤ 20/√z)
    hh (b := R) (fun r hr _ => far_region hz' hB hr (w := w) (fun p hp => by
      have hp' : 0 ≤ p := (sq_nonneg _).trans hp.1
      have h₁ : 2/3 * (z+δ) ≤ √p :=
        (Real.le_sqrt (by positivity) hp').mpr hp.1
      change δ ≤ _
      refine le_trans ?_ (le_abs_self _)
      unfold slope
      linarith [neg_le_abs w]))
  exact (hi R hR le_rfl).trans_eq (by ring)

end Kpz.Profile.Step
