module

public import Kpz.Profile.WaveUniformHalving

/-!
# Balancing the smoothing width against the exit probability

The momentum cutoff can be chosen independently of the step.
Taking it inversely proportional to the square root of the
scaled step gives a uniform bound as the step goes to zero.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open MeasureTheory
open scoped ENNReal

namespace Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h M : ℝ}

lemma Controls.mono {A B : ℝ} (hA : Controls D h A) (hB : A ≤ B) : Controls D h B := by
  obtain ⟨E,hi,he,hb⟩ := hA
  exact ⟨E,hi,he,hb.trans hB⟩

/-- An upper bound on the truncated first moment. The three terms
come from paths on the band, paths starting outside half the band,
and paths that leave it before the end of the interval. -/
def costBound (d h M : ℝ) : ℝ :=
  10^15*(d*h)*M*log (2*d/h)^3 + (4/M + 10^11*(d*h)*log (2*d)^3/√M)

theorem Data.cutoff (H : Data D d) (hd : 2 ≤ d) (hh : 0 < h) (hu : h ≤ 1/(16*d))
    (hm : 1 ≤ M) (hb : h*√M ≤ 1/4) :
    Controls D h (costBound d h M) := by
  have hp : 0 < d := by linarith only [hd]
  have hp' : 0 < M := zero_lt_one.trans_le hm
  have ht : h ≤ 1 := hu.trans ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  have hl := zero_le_one.trans (log_lower hd hh ht)
  have hj : 1 ≤ log (2*d) := by simpa using log_lower hd zero_lt_one le_rfl
  have hj' := zero_le_one.trans hj
  refine (H.all_steps hd hm hh hu hb).mono ?_
  unfold costBound
  refine add_le_add ?_ (add_le_add le_rfl ?_)
  · have he : 0 ≤ d*h*M*log (2*d/h)^3 := by positivity
    linarith only [he]
  · have hr : 10^11*(d*h)*log (2*d)^3/√M =
        (2/M)*(h*((10^11/2)*d*√M*log (2*d)^3)) := by
      field_simp
      linear_combination -(log (d*2)^3) * Real.sq_sqrt hp'.le
    rw [hr]
    gcongr
    · norm_num
    · norm_num

private lemma balanced (hd : 2 ≤ d) (hh : 0 < h) (hu : h ≤ 1/(10^16*d)) :
    let M := 1/(10^8*√(d*h))
    1 ≤ M ∧ h*√M ≤ 1/4 ∧ costBound d h M ≤ 10^9*√(d*h)*log (2*d/h)^3 := by
  have hp : 0 < d := by linarith only [hd]
  have hdh : d*h ≤ 1/10^16 := by
    rw [le_div_iff₀ (by positivity)] at hu ⊢
    linarith only [hu]
  have hs : √(d*h) ≤ 1/10^8 := Real.sqrt_le_iff.mpr
    ⟨by positivity,hdh.trans_eq (by norm_num)⟩
  have ht : h ≤ 1 := hu.trans ((div_le_one (by positivity)).mpr (by linarith only [hd]))
  have hl := log_lower hd hh ht
  have hl' := zero_le_one.trans hl
  have h₁ : 0 ≤ log (2*d) := Real.log_nonneg (by linarith only [hd])
  have h₂ : log (2*d) ≤ log (2*d/h) := Real.log_le_log (by positivity)
    ((le_div_iff₀ hh).mpr (mul_le_of_le_one_right (by positivity) ht))
  let M := 1/(10^8*√(d*h))
  have hm : 1 ≤ M := (one_le_div (by positivity)).mpr (by linarith only [hs])
  have hm' : 0 < M := zero_lt_one.trans_le hm
  have hv := Real.mul_self_sqrt (by positivity : 0 ≤ d*h)
  have h₃ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (d*h))
  rw [hv] at h₃
  have h₄ : d*h*M = √(d*h)/10^8 := by
    unfold M
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  refine ⟨hm,?_,?_⟩
  · have h₅ : √M ≤ M := Real.sqrt_le_iff.mpr ⟨hm'.le,by nlinarith only [hm]⟩
    refine (mul_le_mul_of_nonneg_left h₅ hh.le).trans ?_
    have h₆ := mul_le_mul_of_nonneg_right hd (mul_pos hh hm').le
    linarith only [h₆,h₄,hs]
  · have h₅ : 10^11*(d*h)*log (2*d)^3/√M ≤
        10^3*√(d*h)*log (2*d/h)^3 := by
      refine le_trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr hm)) ?_
      exact mul_le_mul (by linarith only [h₃]) (pow_le_pow_left₀ h₁ h₂ 3)
        (by positivity) (by positivity)
    have h₆ : 4/M = 4*10^8*√(d*h) := by
      unfold M
      rw [div_div_eq_mul_div,div_one,mul_assoc]
    have h₇ := le_mul_of_one_le_right (Real.sqrt_nonneg (d*h)) (one_le_pow₀ hl (n := 3))
    change costBound d h M ≤ _
    unfold costBound
    rw [mul_assoc (10^15:ℝ) (d*h) M,h₄,h₆]
    linarith only [h₅,h₇,Real.sqrt_nonneg (d*h)]

theorem Data.derivative (H : Data D d) (hd : 2 ≤ d) (hh : 0 < h)
    (hu : h ≤ 1/(10^16*d)) :
    Controls D h (10^9*√(d*h)*log (2*d/h)^3) := by
  have hp : 0 < d := by linarith only [hd]
  have ht := hu.trans (one_div_le_one_div_of_le (by positivity : 0 < 16*d)
    (mul_le_mul_of_nonneg_right (by norm_num) hp.le))
  obtain ⟨hm,hz,hb⟩ := balanced hd hh hu
  exact (H.cutoff hd hh ht hm hz).mono hb

end Clock

end Kpz.Profile.UniformColour.Certificate
