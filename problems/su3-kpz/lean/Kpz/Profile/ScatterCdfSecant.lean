import Kpz.Profile.ScatterCdfMoments

/-!
# Comparing distribution functions with a finite resolution

The secants of a translated first absolute moment bound the
probability to the left of the translation. Using one closed and
one open half-line retains the estimate at individual atoms.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ} {h ε : ℝ}

namespace Frequency

lemma abs_shift_integrable (hi : Integrable abs (μ : Measure ℝ)) (z : ℝ) :
    Integrable (fun x => |x-z|) (μ : Measure ℝ) := by
  apply (hi.add (integrable_const |z|)).mono' (by fun_prop)
  exact ae_of_all _ fun x => by simpa using abs_sub x z

private lemma abs_step (hh : 0 ≤ h) (z x : ℝ) :
    (Iic z).indicator (fun _ => 2*h) x ≤ |x-(z+h)| - |x-z|+h ∧
      |x-(z+h)| - |x-z|+h ≤ (Iio (z+h)).indicator (fun _ => 2*h) x := by
  simp only [indicator,mem_Iic,mem_Iio]
  rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem abs_secant (hi : Integrable abs (μ : Measure ℝ)) (hh : 0 ≤ h) (z : ℝ) :
    2*h*(μ : Measure ℝ).real (Iic z) ≤
      translatedMoment μ 1 (z+h)-translatedMoment μ 1 z+h ∧
    translatedMoment μ 1 (z+h)-translatedMoment μ 1 z+h ≤
      2*h*(μ : Measure ℝ).real (Iio (z+h)) := by
  have hi' : Integrable (fun x => |x-(z+h)| - |x-z|) (μ : Measure ℝ) :=
    (abs_shift_integrable hi (z+h)).sub (abs_shift_integrable hi z)
  have hj : Integrable (fun x => |x-(z+h)| - |x-z|+h) (μ : Measure ℝ) :=
    hi'.add (integrable_const h)
  have hl := integral_mono ((integrable_const _).indicator measurableSet_Iic)
    hj (fun x => (abs_step hh z x).1)
  have hu := integral_mono hj ((integrable_const _).indicator measurableSet_Iio)
    (fun x => (abs_step hh z x).2)
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_comm] at hl
  rw [integral_indicator_const _ measurableSet_Iio,smul_eq_mul,mul_comm] at hu
  simp only [integral_add hi' (integrable_const h),
    integral_sub (abs_shift_integrable hi (z+h)) (abs_shift_integrable hi z),
    integral_const,probReal_univ,one_smul] at hl hu
  simpa only [translatedMoment,Real.rpow_one] using And.intro hl hu

def HalfLineBounds (μ ν : ProbabilityMeasure ℝ) (h ε : ℝ) : Prop :=
  ∀ x : ℝ,
    (μ : Measure ℝ).real (Iic x) ≤ (ν : Measure ℝ).real (Iio (x+h)) + ε ∧
    (ν : Measure ℝ).real (Iic x) ≤ (μ : Measure ℝ).real (Iio (x+h)) + ε

theorem half_lines (hi : Integrable abs (μ : Measure ℝ)) (hj : Integrable abs (ν : Measure ℝ))
    (hh : 0 < h) (he : ∀ z, |translatedMoment μ 1 z - translatedMoment ν 1 z| ≤ ε) :
    HalfLineBounds μ ν h (ε/h) := by
  intro x
  have h₁ := abs_secant hi hh.le x
  have h₂ := abs_secant hj hh.le x
  have ha := abs_le.mp (he x)
  have hb := abs_le.mp (he (x+h))
  constructor <;> apply le_of_mul_le_mul_left _ hh <;> rw [mul_add,mul_div_cancel₀ _ hh.ne'] <;> linarith

theorem integrable_rescaled (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (k : ℝ) :
    Integrable abs (rescaledFrequency hq h₀ ht k : Measure ℝ) := by
  let r := (|k|^(3/2:ℝ))⁻¹
  change Integrable abs ((Sk q k).map (fun x => r*x))
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have hi := integrable_abs_of_ward (Ik_univ hq h₀ ht k) (Sk_ward hq h₀ ht k)
  simpa only [Function.comp_def,abs_mul] using hi.const_mul |r|

end Frequency
open Frequency

theorem StrongLimit.frequency_half_lines (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ h : ℝ, 0 < h →
      HalfLineBounds μ (rescaledFrequency hq h₀ ht k) h (C*|k|^η/h) := by
  obtain ⟨C,η,hC,hη,he⟩ := H.frequency_translated_rate hd hq h₀ ht hμ zero_lt_one (by norm_num)
  have hi : Integrable abs (μ : Measure ℝ) := by
    simpa only [Real.rpow_one] using (H.frequency_moment hd hq h₀ ht hμ zero_lt_one (by norm_num)).1
  refine ⟨C,η,hC,hη,fun k hk _ hh => half_lines hi (integrable_rescaled hq h₀ ht k) hh ?_⟩
  intro z
  rw [abs_sub_comm]
  exact he k hk z

end Kpz.Profile
