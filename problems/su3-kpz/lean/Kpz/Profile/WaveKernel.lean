import Kpz.Profile.WaveWindow

/-!
# Averaging the spectral action against a density

A positive density gives a bound on the mean loss by Fubini. For the
imaginary part of a signed average we also need its second moment.
Weighted Cauchy--Schwarz gives the square of an integral of pointwise
standard deviations, without requiring independence of the phases.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {b Y : X → ℝ}
  {g : Ω → X → ℝ} {A C : ℝ}

def weighted (ν : Measure X) (b : X → ℝ) (g : Ω → X → ℝ) (z : Ω) :=
  ∫ x, b x * g z x ∂ν

lemma measurable_weighted (ν : Measure X) [SFinite ν]
    (hb : Measurable b) (hg : Measurable (Function.uncurry g)) :
    Measurable (weighted ν b g) :=
  ((hb.comp measurable_snd).mul hg).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] [SFinite ν] in
lemma integrable_weighted_at (hb : Integrable b ν)
    (hg : ∀ z, Measurable (g z)) (ha : ∀ z x, |g z x| ≤ A) (z : Ω) :
    Integrable (fun x => b x * g z x) ν := by
  refine (hb.abs.mul_const A).mono' (hb.aestronglyMeasurable.mul
    (hg z).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha _ _) (abs_nonneg _)

lemma weighted_mean (hb : Integrable b ν) (hg : Measurable (Function.uncurry g))
    (ha : ∀ z x, |g z x| ≤ A) :
    Integrable (weighted ν b g) μ ∧
    (∫ z, weighted ν b g z ∂μ) = ∫ x, b x * (∫ z, g z x ∂μ) ∂ν ∧
    Integrable (fun x => b x * (∫ z, g z x ∂μ)) ν := by
  let f := fun p : Ω × X => b p.2 * g p.1 p.2
  have hi : Integrable f (μ.prod ν) := by
    refine ((hb.abs.mul_const A).comp_snd μ).mono'
      ((hb.comp_snd μ).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun p => ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha _ _) (abs_nonneg _)
  refine ⟨hi.integral_prod_left,?_,?_⟩
  · unfold weighted
    rw [← integral_prod _ hi,integral_prod_symm _ hi]
    exact integral_congr_ae (.of_forall fun x =>
      integral_const_mul (μ := μ) (b x) (fun z => g z x))
  · refine hi.integral_prod_right.congr (.of_forall fun x => ?_)
    exact integral_const_mul (μ := μ) (b x) (fun z => g z x)

omit [SFinite ν] in
private lemma pointwise_schwarz (hb : Integrable b ν)
    (hY : Measurable Y) (hy : ∀ x, 1 ≤ Y x)
    (hi : Integrable (fun x => |b x| * Y x) ν) (hc : 0 < C)
    (hw : (∫ x, |b x| * Y x ∂ν) ≤ C)
    (hg : Measurable (Function.uncurry g)) (ha : ∀ z x, |g z x| ≤ 1)
    (z : Ω) : weighted ν b g z ^ 2 ≤ C *
      weighted ν (fun x => |b x|) (fun z x => g z x ^ 2 / Y x) z := by
  let a := weighted ν b g z
  have hg' (z) : Measurable (g z) := hg.comp measurable_prodMk_left
  have hn (z x) : |g z x ^ 2 / Y x| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (hy x)))]
    apply div_le_one_of_le₀ _ (zero_le_one.trans (hy x))
    rw [← sq_abs]
    exact (pow_le_one₀ (abs_nonneg _) (ha z x)).trans (hy x)
  have hf := (integrable_weighted_at hb hg' ha z).const_mul (2*a)
  have h₁ := hi.const_mul (a^2/C)
  have h₂ := (integrable_weighted_at hb.abs
    (g := fun z x => g z x^2/Y x) (fun z => ((hg' z).pow_const _).div hY) hn z).const_mul C
  have ht : (∫ x, 2*a * (b x * g z x) ∂ν) ≤
      ∫ x, a^2/C * (|b x| * Y x) + C * (|b x| * (g z x^2/Y x)) ∂ν := by
    refine integral_mono hf (h₁.add h₂) (fun x => ?_)
    have hp := zero_lt_one.trans_le (hy x)
    calc
      _ ≤ |2*a * (b x * g z x)| := le_abs_self _
      _ = |b x| * (2 * |a| * |g z x|) := by
        simp only [abs_mul,abs_of_pos (zero_lt_two : (0:ℝ)<2)]
        ring
      _ ≤ |b x| * (a^2/C * Y x + C * (g z x^2/Y x)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        field_simp
        nlinarith [sq_nonneg (|a| * Y x - C * |g z x|),
          congrArg (fun r => r * Y x ^ 2) (sq_abs a),
          congrArg (fun r => C ^ 2 * r) (sq_abs (g z x))]
      _ = _ := by ring
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at ht
  have hw' := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ a^2/C)
  rw [div_mul_cancel₀ _ hc.ne'] at hw'
  change a^2 ≤ C * ∫ x, |b x| * (g z x^2/Y x) ∂ν
  change 2*a*a ≤ _ at ht
  linarith only [ht,hw']

theorem weighted_second (hb : Integrable b ν)
    (hY : Measurable Y) (hy : ∀ x, 1 ≤ Y x)
    (hi : Integrable (fun x => |b x| * Y x) ν) (hc : 0 < C)
    (hw : (∫ x, |b x| * Y x ∂ν) ≤ C)
    (hg : Measurable (Function.uncurry g)) (ha : ∀ z x, |g z x| ≤ 1)
    (h₂ : ∀ᵐ x ∂ν, b x ≠ 0 → (∫ z, g z x^2 ∂μ) ≤ A^2 * Y x^2) :
    Integrable (fun z => weighted ν b g z ^ 2) μ ∧
    (∫ z, weighted ν b g z ^ 2 ∂μ) ≤ (C*A)^2 := by
  let f := fun z x => g z x ^ 2 / Y x
  have hm : Measurable (Function.uncurry f) :=
    (hg.pow_const _).div (hY.comp measurable_snd)
  have hn (z x) : |f z x| ≤ 1 := by
    dsimp only [f]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (zero_le_one.trans (hy x)))]
    apply div_le_one_of_le₀ _ (zero_le_one.trans (hy x))
    rw [← sq_abs]
    exact (pow_le_one₀ (abs_nonneg _) (ha z x)).trans (hy x)
  obtain ⟨hf,he,hfi⟩ := weighted_mean (μ := μ) hb.abs hm hn
  have h := pointwise_schwarz hb hY hy hi hc hw hg ha
  have h' : Integrable (fun z => weighted ν b g z ^ 2) μ := by
    refine (hf.const_mul C).mono' ((weighted_mean (μ := μ) hb hg ha).1.aestronglyMeasurable.pow 2) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h z
  refine ⟨h',(integral_mono h' (hf.const_mul C) h).trans ?_⟩
  rw [integral_const_mul,he]
  have hb' : (∫ x, |b x| * (∫ z, f z x ∂μ) ∂ν) ≤
      ∫ x, A^2 * (|b x| * Y x) ∂ν := by
    refine integral_mono_ae hfi (hi.const_mul _) ?_
    filter_upwards [h₂] with x hx
    by_cases ht : b x = 0
    · simp [ht]
    have hp := zero_lt_one.trans_le (hy x)
    dsimp only [f]
    rw [integral_div,mul_left_comm (A^2)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [div_le_iff₀ hp,mul_assoc,← sq]
    exact hx ht
  rw [integral_const_mul] at hb'
  apply (mul_le_mul_of_nonneg_left hb' hc.le).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (sq_nonneg A)) hc.le).trans_eq
  ring

end Kpz.Profile.Cut
