module

public import Kpz.Profile.WaveAngleMean

/-!
# From an exponential moment to a weighted logarithmic moment

Let two complex numbers be reciprocals after conjugation. A continuous
argument of the first controls the logarithms of their moduli. Using
a tangent line to the logarithm at a deterministic scale separates
the weight from the mean square errors of the two numbers.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle


def energy (a b : ℂ) := ‖a - 1‖^2 + ‖b - 1‖^2

lemma energy_nonneg (a b : ℂ) : 0 ≤ energy a b := by unfold energy; positivity

lemma norm_energy (a b : ℂ) : ‖a‖ ≤ 2 + energy a b := by
  have ht := norm_sub_norm_le a 1
  rw [norm_one] at ht
  unfold energy
  nlinarith [sq_nonneg (‖a-1‖-1),sq_nonneg ‖b-1‖]

lemma exp_im {z a b : ℂ} (ha : Complex.exp (Complex.I*z) = a)
    (hb : a * conj b = 1) : exp |z.im| ≤ 2 + energy a b := by
  have hn := congrArg norm ha
  rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub] at hn
  rcases le_total z.im 0 with h | h
  · rw [abs_of_nonpos h, hn]
    exact norm_energy _ _
  have he := congrArg norm hb
  rw [norm_one,norm_mul,Complex.norm_conj,← hn,Real.exp_neg] at he
  have he' : Real.exp z.im = ‖b‖ := by
    rw [← one_mul (Real.exp _),← he]
    field_simp
  rw [abs_of_nonneg h,he',energy,add_comm (‖a-1‖^2)]
  exact norm_energy _ _

lemma weighted_log {p L : ℝ} {z a b : ℂ} (hL : 1 ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 2) (ha : Complex.exp (Complex.I*z) = a)
    (hb : a * conj b = 1) :
    p * |z.im| ≤ (log L + 2) * p + (2/L) * energy a b := by
  have hl : 0 < L := by linarith
  have hi := add_one_le_exp (|z.im| - log L)
  rw [Real.exp_sub,Real.exp_log hl] at hi
  have he := hi.trans (div_le_div_of_nonneg_right (exp_im ha hb) hl.le)
  have h : |z.im| ≤ log L + 2 + energy a b / L := by
    rw [add_div] at he
    linarith [show 2/L ≤ 2 from (div_le_iff₀ hl).mpr (by linarith)]
  refine (mul_le_mul_of_nonneg_left h hp).trans ?_
  rw [mul_add,mul_comm p (log L+2),div_mul_eq_mul_div,mul_div_assoc']
  exact add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp' (energy_nonneg _ _)) hl.le)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : Ω → ℝ} {z a b : Ω → ℂ} {L K M : ℝ}

theorem weighted_im (hL : 1 ≤ L)
    (hz : Measurable z) (hp : Integrable p μ) (hn : ∀ ω, 0 ≤ p ω) (hu : ∀ ω, p ω ≤ 2)
    (hs : ∫ ω, p ω ∂μ ≤ K) (ha : ∀ ω, Complex.exp (Complex.I*z ω) = a ω)
    (hb : ∀ ω, a ω * conj (b ω) = 1)
    (he : Integrable (fun ω => energy (a ω) (b ω)) μ)
    (hm : ∫ ω, energy (a ω) (b ω) ∂μ ≤ M) :
    Integrable (fun ω => p ω * |(z ω).im|) μ ∧
      ∫ ω, p ω * |(z ω).im| ∂μ ≤ (log L + 2)*K + (2/L)*M := by
  have hi := hp.const_mul (log L + 2)
  have hj := he.const_mul (2/L)
  have hw (ω) := weighted_log hL (hn ω) (hu ω) (ha ω) (hb ω)
  have hk : Integrable (fun ω => p ω * |(z ω).im|) μ := by
    have hg := continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp hz)
    refine (hi.add hj).mono' (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hn ω) (abs_nonneg _))]
    exact hw ω
  refine ⟨hk,(integral_mono hk (hi.add hj) hw).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul,integral_const_mul]
  have hl := log_nonneg hL
  have hl' : 0 < L := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
    (mul_le_mul_of_nonneg_left hm (by positivity))

end Kpz.Profile.Cut.Angle
