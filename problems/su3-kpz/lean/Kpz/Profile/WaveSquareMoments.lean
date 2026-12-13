module

public import Kpz.Profile.WaveSquareBeta
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Identifying a beta law from the moment recursion

On the unit interval the exponential series can be integrated
termwise at every complex argument. This gives a convenient way to
turn the rotation identity for moments into an equality of laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Square.BetaLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {a D : ℕ}

private lemma expansion (hm : Measurable Y) (hy : ∀ᵐ x ∂μ, Y x ∈ Icc (0:ℝ) 1)
    (z : ℂ) :
    complexMGF Y μ z =
      ∑' n : ℕ, z^n / n.factorial * Complex.ofReal (∫ x, Y x ^ n ∂μ) := by
  let F (n : ℕ) (x : Ω) := z^n / n.factorial * ((Y x ^ n : ℝ) : ℂ)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖z‖^n / n.factorial := by
    filter_upwards [hy] with x hx
    unfold F
    rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1 hx.2)
  have hi (n : ℕ) : Integrable (F n) μ :=
    (integrable_const _).mono' (by unfold F; fun_prop) (hb n)
  have hs : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      _ (Real.summable_pow_div_factorial ‖z‖)
    intro n
    simpa using integral_mono_ae (hi n).norm (integrable_const _) (hb n)
  have he (x : Ω) : Complex.exp (z * Y x) = ∑' n : ℕ, F n x := by
    rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    apply tsum_congr
    intro n
    unfold F
    rw [mul_pow,Complex.ofReal_pow]
    ring
  unfold complexMGF
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  apply tsum_congr
  intro n
  unfold F
  rw [integral_const_mul,integral_complex_ofReal]

private lemma supported (a b : ℝ) :
    ∀ᵐ x ∂betaMeasure a b, x ∈ Icc (0:ℝ) 1 := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal _ _).ennreal_ofReal
  rw [betaMeasure,ae_withDensity_iff hm]
  filter_upwards with x
  intro hx
  exact ⟨le_of_not_gt fun h => hx (betaPDF_eq_zero_of_nonpos h.le),
    le_of_not_gt fun h => hx (betaPDF_eq_zero_of_one_le h.le)⟩

theorem of_recurrence (ha : 0 < a) (hd : a ≤ D) (hm : Measurable Y)
    (hy : ∀ᵐ x ∂μ, Y x ∈ Icc (0:ℝ) 1) (he : a = D → ∀ᵐ x ∂μ, Y x = 1)
    (hr : ∀ p : ℕ,
      ((D:ℝ)+p) * (∫ x, Y x ^ (p+1) ∂μ) = ((a:ℝ)+p) * ∫ x, Y x ^ p ∂μ) :
    BetaLaw μ Y a D := by
  refine ⟨ha,hd,hm,he,?_⟩
  intro hD
  let ν := betaMeasure a ((D:ℝ)-a)
  have hν : IsProbabilityMeasure ν := isProbabilityMeasureBeta
    (by positivity) (sub_pos.mpr (by exact_mod_cast hD))
  have hβ : BetaLaw ν id a D := ⟨ha,hd,measurable_id,
    (fun h => False.elim (hD.ne h)),fun _ => Measure.map_id⟩
  have hE (p : ℕ) : (∫ x, Y x^p ∂μ) = ∫ y, (id y)^p ∂ν := by
    induction p with
    | zero => simp
    | succ p ih =>
      have hpos : 0 < D := by omega
      apply mul_left_cancel₀ (show (D:ℝ)+p ≠ 0 by positivity)
      rw [hr p,hβ.recurrence p,ih]
  change μ.map Y = ν
  conv_rhs => rw [← Measure.map_id (μ:=ν)]
  apply Measure.ext_of_complexMGF_eq hm.aemeasurable aemeasurable_id
  ext1 z
  rw [expansion hm hy,expansion measurable_id (supported a ((D:ℝ)-a))]
  exact tsum_congr fun n => by rw [hE n]

end Kpz.Profile.UniformColour.Certificate.Square.BetaLaw
