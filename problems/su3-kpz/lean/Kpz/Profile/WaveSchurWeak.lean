module

public import Kpz.Profile.WaveSchurSignedTail
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Exponentially bounded cumulative distributions

A common tail bound makes convergence of the cumulative functions
sufficient for convergence of every moment. Testing against complex
exponentials also gives weak convergence of the probability measures.
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kpz.Profile.Schur.Tail

def Bound (μ : Measure ℝ) (C : ℝ) := ∀ x, |tail μ x| ≤ C * exp (-|x|)

variable {C D : ℝ} {k : ℕ} {μ : Measure ℝ}

lemma Bound.nonneg (h : Bound μ C) : 0 ≤ C := by
  simpa only [abs_zero,neg_zero,exp_zero,mul_one] using (abs_nonneg _).trans (h 0)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f g : ℝ → E}

omit [CompleteSpace E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] in
lemma Bound.product (h : Bound μ C) (help : ∀ x, ‖g x‖ ≤ D*|x|^k) (x : ℝ) :
    |tail μ x| * ‖g x‖ ≤ C*D*(|x|^k * exp (-|x|)) := by
  have := h.nonneg
  exact (mul_le_mul (h x) (help x) (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [CompleteSpace E] [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] in
lemma Bound.weight (h : Bound μ C) (hg : Continuous g) (help : ∀ x, ‖g x‖ ≤ D*|x|^k) :
    Integrable (fun x => |tail μ x| * ‖g x‖) := by
  refine ((tail_integrable_bound k).const_mul (C*D)).mono'
    (((measurable_tail μ).norm.mul hg.norm.measurable).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  exact h.product help x

variable {ν : ℕ → Measure ℝ} [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]

lemma convergence (h : ∀ᶠ i in atTop, Bound (ν i) C)
    (hc : ∀ x, Tendsto (fun i => cdf (ν i) x) atTop (𝓝 (cdf μ x)))
    (hg : Continuous g) (hd : ∀ x, HasDerivAt f (g x) x) (he : ∀ x, ‖g x‖ ≤ D*|x|^k) :
    Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hl (x : ℝ) : Tendsto (fun i => tail (ν i) x) atTop (𝓝 (tail μ x)) := by
    by_cases hx : x < 0
    · simpa only [tail,hx,ite_true] using (hc x).neg
    simpa only [tail,hx,ite_false] using (hc x).const_sub 1
  have hm : Bound μ C := fun x => le_of_tendsto (hl x).abs (h.mono fun _ hh => hh x)
  have hp : Tendsto (fun i => ∫ x, tail (ν i) x • g x) atTop
      (𝓝 (∫ x, tail μ x • g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => C*D*(|x|^k * exp (-|x|))) ?_ ?_ ((tail_integrable_bound k).const_mul (C*D))
      (.of_forall fun x => (hl x).smul tendsto_const_nhds)
    · exact .of_forall fun i => ((measurable_tail _).smul hg.measurable).aestronglyMeasurable
    filter_upwards [h] with i hi
    exact .of_forall fun x => by rw [norm_smul,Real.norm_eq_abs]; exact hi.product he x
  rw [(formula μ hg hd (hm.weight hg he)).2]
  exact (hp.const_add (f 0)).congr' (h.mono fun _ hi => (formula _ hg hd (hi.weight hg he)).2.symm)

end

private lemma slope (k : ℕ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => z^k) ((k:ℝ)*x^(k-1)) x := by
  exact ((hasDerivAt_id' x).pow k).congr_deriv (mul_one _)

private lemma size (k : ℕ) (x : ℝ) : ‖(k:ℝ)*x^(k-1)‖ ≤ (k:ℝ)*|x|^(k-1) := by
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,Nat.abs_cast,le_rfl]

lemma Bound.integrable [IsProbabilityMeasure μ] (h : Bound μ C) (k : ℕ) :
    Integrable (fun x : ℝ => x^k) μ := by
  have hc : Continuous (fun x : ℝ => (k:ℝ)*x^(k-1)) := by fun_prop
  exact (formula μ hc (slope k) (h.weight hc (size k))).1

theorem moment {ν : ℕ → Measure ℝ} [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ᶠ i in atTop, Bound (ν i) C)
    (hc : ∀ x, Tendsto (fun i => cdf (ν i) x) atTop (𝓝 (cdf μ x))) (k : ℕ) :
    Tendsto (fun i => ∫ x, x^k ∂ν i) atTop (𝓝 (∫ x, x^k ∂μ)) :=
  convergence h hc (g:=fun x : ℝ => (k:ℝ)*x^(k-1)) (by fun_prop) (slope k) (size k)

open Complex in
theorem weak {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ᶠ i in atTop, Bound (ν i) C)
    (hc : ∀ x, Tendsto (fun i => cdf (ν i) x) atTop (𝓝 (cdf μ x))) : Tendsto ν atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let f := fun x : ℝ => Complex.exp ((t:ℂ)*x*I)
  let g := fun x : ℝ => f x * ((t:ℂ)*I)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    simpa only [Complex.ofReal_one,mul_one] using
      ((((hasDerivAt_id' x).ofReal_comp).const_mul (t:ℂ)).mul_const I).cexp
  have he (x : ℝ) : ‖g x‖ ≤ |t| * |x|^(0:ℕ) := by
    simp [g,f,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,Real.norm_eq_abs]
  simp_rw [charFun_apply_real]
  exact convergence h hc (g:=g) (by unfold g f; fun_prop) hd he

end Kpz.Profile.Schur.Tail
