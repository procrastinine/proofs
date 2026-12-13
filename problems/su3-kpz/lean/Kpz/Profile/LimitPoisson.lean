import Kpz.Profile.LimitDamped

/-!
# Products over Poisson lists

Take an independent sequence of labels and a Poisson count, and use the
initial segment of that length. This gives a probability space for the
product, including when the intensity vanishes. The polynomial moment bound
is uniform in the Poisson parameter.
-/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Kpz.Profile

/-- A realization of a list as a length and an independent stream of labels. -/
abbrev Sample (X : Type*) := ℕ × (ℕ → X)

variable {X : Type*} [MeasurableSpace X]

def sampleLaw (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] : Measure (Sample X) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => ν)

instance (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sampleLaw r ν) := by unfold sampleLaw; infer_instance

theorem sample_length (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν] :
    HasLaw Prod.fst (poissonMeasure r) (sampleLaw r ν) :=
  ⟨measurable_fst.aemeasurable, by rw [sampleLaw,Measure.map_fst_prod,measure_univ,one_smul]⟩

def sampleProduct (f : X → ℂ) (s : Sample X) : ℂ :=
  ∏ j ∈ Finset.range s.1, f (s.2 j)

lemma measurable_sampleProduct {f : X → ℂ} (hf : Measurable f) :
    Measurable (sampleProduct f) := by
  refine measurable_from_prod_countable_right fun n => ?_
  simp only [sampleProduct]
  exact Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)

lemma joint_sampleProduct {Ω : Type*} [MeasurableSpace Ω] {F : Ω → X → ℂ}
    (h : Measurable (Function.uncurry F)) :
    Measurable (fun z : Sample X × Ω => sampleProduct (F z.2) z.1) := by
  let g := fun y : ℕ × ((ℕ → X) × Ω) => sampleProduct (F y.2.2) (y.1,y.2.1)
  have hg : Measurable g := by
    apply measurable_from_prod_countable_right
    intro n
    simp only [g,sampleProduct]
    exact Finset.measurable_prod _ fun i _ => h.comp
      (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  exact hg.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

omit [MeasurableSpace X] in
lemma norm_sampleProduct {f : X → ℂ} (hf : ∀ x, ‖f x‖ = 1) (s : Sample X) :
    ‖sampleProduct f s‖ = 1 := by
  simp [sampleProduct, norm_prod, hf]

/-- The generating function is entire in the single-label mean. -/
theorem poisson_generating (r : ℝ≥0) (z : ℂ) :
    (∫ n, z^n ∂poissonMeasure r) = Complex.exp ((r:ℂ)*(z-1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' n : ℕ, (exp (-(r:ℝ)):ℂ) * (((r:ℂ)*z)^n / (n.factorial:ℂ)) := by
      congr with n
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast, mul_pow]
      push_cast
      ring
    _ = (exp (-(r:ℝ)):ℂ) * Complex.exp ((r:ℂ)*z) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((r:ℂ)*z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      ring_nf

private theorem product_fixed_length (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (n : ℕ) :
    (∫ x : ℕ → X, sampleProduct f (n,x) ∂Measure.infinitePi (fun _ => ν)) =
      (∫ u, f u ∂ν)^n := by
  let s := Finset.range n
  let g : (s → X) → ℂ := fun x => ∏ j, f (x j)
  have hm : Measurable g := Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)
  have hg := integral_restrict_infinitePi (fun _ : ℕ => ν) (s := s) (f := g)
    hm.aestronglyMeasurable
  have he (x : ℕ → X) : sampleProduct f (n,x) = g (s.restrict x) :=
    (Finset.prod_finset_coe (fun i => f (x i)) s).symm
  simp_rw [he]
  rw [hg]
  unfold g
  rw [integral_fintype_prod_eq_prod (fun _ : s => f)]
  simp [s]

/-- The exponential formula holds whenever the product is integrable. -/
theorem poisson_product_of_integrable (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (hi : Integrable (sampleProduct f) (sampleLaw r ν)) :
    (∫ s, sampleProduct f s ∂sampleLaw r ν) = Complex.exp ((r:ℂ)*((∫ u, f u ∂ν)-1)) := by
  rw [sampleLaw,integral_prod _ hi]
  simp_rw [product_fixed_length ν hf]
  exact poisson_generating _ _

/-- Averaging the conditional product over the actual Poisson law
gives the exponential of the intensity-weighted mean increment. -/
theorem poisson_product (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    (∫ s, sampleProduct f s ∂sampleLaw r ν) = Complex.exp ((r:ℂ)*((∫ u, f u ∂ν)-1)) := by
  have hi : Integrable (sampleProduct f) (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono' (measurable_sampleProduct hf).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct hu s).le)
  exact poisson_product_of_integrable r ν hf hi

/-- The nonnegative attenuation in the Poisson product. -/
def poissonLoss (r : ℝ≥0) (ν : Measure X) (f : X → ℂ) : ℝ :=
  (r:ℝ)*(1 - (∫ x, f x ∂ν).re)

lemma poissonLoss_nonneg (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hu : ∀ x, ‖f x‖ = 1) : 0 ≤ poissonLoss r ν f := by
  have hh : ‖∫ x, f x ∂ν‖ ≤ 1 :=
    (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) (.of_forall fun x => (hu x).le)).trans_eq
      (by simp)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((Complex.re_le_norm _).trans hh))

/-- The average real part is a damped cosine. -/
theorem poisson_product_real (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    (∫ s, (sampleProduct f s).re ∂sampleLaw r ν) =
      exp (-poissonLoss r ν f) * cos ((r:ℝ) * (∫ u, f u ∂ν).im) := by
  have hi : Integrable (sampleProduct f) (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono' (measurable_sampleProduct hf).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct hu s).le)
  have hre : (∫ s, (sampleProduct f s).re ∂sampleLaw r ν) =
      (∫ s, sampleProduct f s ∂sampleLaw r ν).re := integral_re hi
  rw [hre,poisson_product r ν hf hu,Complex.exp_re,poissonLoss]
  simp [Complex.mul_re,Complex.mul_im]
  left
  ring

/-- The single-label imaginary part determines the phase, while the real
part gives the loss in the expectation of the squared distance. -/
theorem poisson_cost (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    (∫ s, ‖1 - sampleProduct f s‖^2 / 2 ∂sampleLaw r ν) =
      1 - exp (-poissonLoss r ν f) * cos ((r:ℝ) * (∫ u, f u ∂ν).im) := by
  have hi : Integrable (sampleProduct f) (sampleLaw r ν) :=
    (integrable_const (1:ℝ)).mono' (measurable_sampleProduct hf).aestronglyMeasurable
      (.of_forall fun s => (norm_sampleProduct hu s).le)
  have he (s : Sample X) : ‖1 - sampleProduct f s‖^2 / 2 = 1 - (sampleProduct f s).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      norm_sampleProduct hu, one_mul, Complex.conj_re]
    ring
  simp_rw [he]
  have hiReal : Integrable (fun s => (sampleProduct f s).re) (sampleLaw r ν) := hi.re
  rw [integral_sub (integrable_const _) hiReal,poisson_product_real r ν hf hu,
    integral_const,probReal_univ,one_smul]

theorem poisson_exponential (r : ℝ≥0) (t : ℝ) :
    Integrable (fun n : ℕ => exp (t*(1+n))) (poissonMeasure r) ∧
    (∫ n, exp (t*(1+n)) ∂poissonMeasure r) = exp (t + (r:ℝ)*(exp t - 1)) := by
  have he (n : ℕ) : exp (t*(1+n)) = exp t * (exp t)^n := by
    rw [show t*(1+n) = t + (n:ℝ)*t by ring, exp_add, exp_nat_mul]
  simp_rw [he]
  constructor
  · apply Integrable.const_mul
    rw [integrable_poissonMeasure_iff]
    refine ((Real.summable_pow_div_factorial ((r:ℝ)*exp t)).mul_left (exp (-(r:ℝ)))).congr
      (fun n => ?_)
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  · rw [integral_const_mul, exp_add]
    congr 1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_exp]
    simp_rw [Complex.ofReal_pow]
    rw [poisson_generating]
    push_cast
    rfl

private lemma moment_scale (r : ℝ≥0) :
    let t := (2*(1+(r:ℝ)))⁻¹
    t + (r:ℝ)*(exp t - 1) ≤ 2 := by
  let t := (2*(1+(r:ℝ)))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : 2*t*(1+(r:ℝ)) = 1 := by unfold t; field_simp
  have hh : t ≤ 1/2 := by nlinarith only [he,mul_nonneg ht.le r.coe_nonneg]
  have hb : exp t ≤ 1+2*t := by
    apply (exp_bound_div_one_sub_of_interval ht.le (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hh ht.le]
  change t + (r:ℝ)*(exp t - 1) ≤ _
  nlinarith only [he,ht,mul_le_mul_of_nonneg_left hb r.coe_nonneg]

def momentConstant (p : ℕ) : ℝ := (p.factorial:ℝ)*2^p*exp 2

/-- All polynomial moments of a Poisson count have bounds of the same
degree in one plus its intensity, including intensity zero. -/
theorem poisson_moment (r : ℝ≥0) (p : ℕ) :
    Integrable (fun n : ℕ => (1+(n:ℝ))^p) (poissonMeasure r) ∧
    (∫ n, (1+(n:ℝ))^p ∂poissonMeasure r) ≤ momentConstant p * (1+(r:ℝ))^p := by
  let a := 2*(1+(r:ℝ))
  have ha : 0 < a := by unfold a; positivity
  let D := (p.factorial:ℝ)*a^p
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨hi,he⟩ := poisson_exponential r a⁻¹
  have hm (n : ℕ) : ‖(1+(n:ℝ))^p‖ ≤ D * exp (a⁻¹*(1+n)) := by
    have hh := Real.pow_div_factorial_le_exp (a⁻¹*(1+n)) (by positivity) p
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh hD)
    unfold D
    rw [mul_pow a⁻¹, inv_pow]
    field_simp
  refine ⟨(hi.const_mul D).mono' Measurable.of_discrete.aestronglyMeasurable
    (.of_forall hm),?_⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul D) (.of_forall hm)).trans ?_
  rw [integral_const_mul, he]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (moment_scale r)) hD).trans_eq ?_
  unfold D a momentConstant
  rw [mul_pow (2:ℝ)]
  ring

theorem sample_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : Ω → ℕ} {r : ℝ≥0} (h : HasLaw m (poissonMeasure r) μ) (p : ℕ) :
    Integrable (fun u => (1+(m u:ℝ))^p) μ ∧
    (∫ u, (1+(m u:ℝ))^p ∂μ) ≤ momentConstant p * (1+(r:ℝ))^p := by
  have hh := poisson_moment r p
  rw [← h.map_eq] at hh
  rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable h.aemeasurable,
    integral_map h.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at hh
  exact hh

end Kpz.Profile
