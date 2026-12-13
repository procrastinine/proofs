module

public import Kpz.Profile.WaveUniformStretches
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The two orientations of a stretch on a block

The exponential second moments of the lengths for a block and the
inverse adjoint control the second moment of the logarithm. Combining
this estimate with the costs of the two changes of basis gives a
uniform bound for products of up to eight segments.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {m a b : ℝ}

lemma exponential_short (ha : a ∈ Icc (0:ℝ) 0.404) : exp a ≤ 1+1.5*a := by
  have h₀ : 0 < 1-a/2 := by linarith only [ha.2]
  have hh : (1-a/2)*exp (a/2) ≤ 1 := by
    have h := Real.add_one_le_exp (-(a/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith only [h]
  have ht := pow_le_pow_left₀ (mul_nonneg h₀.le (Real.exp_pos _).le) hh 2
  rw [mul_pow,sq (exp _),← Real.exp_add,add_halves,one_pow] at ht
  have h₁ : 1 ≤ (1-a/2)^2*(1+1.5*a) := by
    have h₂ : 0 ≤ 0.5-1.25*a+0.375*a^2 := by
      have h₃ := mul_nonneg (sub_nonneg.mpr ha.2)
        (show 0 ≤ 1.25-0.375*(0.404+a) by linarith only [ha.2])
      linarith only [h₃]
    linarith only [mul_nonneg ha.1 h₂]
  exact le_of_mul_le_mul_left (ht.trans h₁) (sq_pos_of_pos h₀)

lemma log_quadratic (x : ℝ) : 4*x^2 ≤ exp (2*x)+exp (-(2*x))-2 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) (Real.self_le_sinh_iff.mpr (abs_nonneg x)) 2
  have h' : x^2 ≤ (Real.sinh x)^2 := by
    rcases abs_cases x with ⟨hx,_⟩|⟨hx,_⟩ <;> simpa only [hx,Real.sinh_neg,neg_sq] using h
  have hm : exp x * exp (-x) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [Real.sinh_eq] at h'
  rw [two_mul,neg_add,Real.exp_add,Real.exp_add]
  linarith only [h',hm]

/-- The two exponents include the respective changes of drift.
Their sum on a block is four times the dimension fraction times
the segment parameter. -/
structure Block (μ : ProbabilityMeasure ℝ) (a b : ℝ) : Prop where
  left : 0 ≤ a
  right : 0 ≤ b
  small : a+b ≤ 0.404
  forward : Integrable (fun x => exp (2*x)) (μ : Measure ℝ)
  backward : Integrable (fun x => exp (-(2*x))) (μ : Measure ℝ)
  up : (∫ x, exp (2*x) ∂(μ : Measure ℝ)) ≤ exp a
  down : (∫ x, exp (-(2*x)) ∂(μ : Measure ℝ)) ≤ exp b

variable {μ : ProbabilityMeasure ℝ}

theorem Block.variance (h : Block μ a b) :
    (∫ x, x^2 ∂(μ : Measure ℝ)) ≤ 1.5*(a+b)/4 := by
  let f := fun x : ℝ => (exp (2*x) + exp (-(2*x)) - 2) / 4
  have hi : Integrable (fun x => exp (2*x) + exp (-(2*x))) (μ : Measure ℝ) :=
    h.forward.add h.backward
  have hf : Integrable f (μ : Measure ℝ) :=
    (hi.sub (integrable_const _)).div_const _
  have hs (x : ℝ) : x^2 ≤ f x := by unfold f; linarith only [log_quadratic x]
  have ht : Integrable (fun x : ℝ => x^2) (μ : Measure ℝ) :=
    hf.mono' (by fun_prop) (.of_forall fun x => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hs x)
  refine (integral_mono ht hf hs).trans ?_
  unfold f
  rw [integral_div,integral_sub hi (integrable_const _),integral_add h.forward h.backward,
    integral_const,probReal_univ,one_smul]
  linarith only [h.up,h.down,
    exponential_short (show a ∈ Icc (0:ℝ) 0.404 from ⟨h.left, by linarith only [h.small,h.right]⟩),
    exponential_short (show b ∈ Icc (0:ℝ) 0.404 from ⟨h.right, by linarith only [h.small,h.left]⟩)]

lemma Block.estimate (h : Block μ a b) : logRMS μ ≤ 0.4 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,h.variance.trans (by linarith only [h.small])⟩

def changes (M U : ℝ) : Prop :=
  ∃ (μ ν : ProbabilityMeasure ℝ) (X : Fin 8 → ProbabilityMeasure ℝ)
    (a b : Fin 8 → ℝ), Endpoint μ M ∧ Endpoint ν M ∧ (∀ i, Block (X i) (a i) (b i)) ∧
    U ≤ logRMS μ + logRMS ν + ∑ i, logRMS (X i)

lemma changes.bound {U : ℝ} (h : changes m U) (hm : 1 ≤ m) : U ≤ log m+15 := by
  obtain ⟨μ,ν,X,a,b,hμ,hν,hX,hU⟩ := h
  have h₁ : (∑ i, logRMS (X i)) ≤ ∑ _ : Fin 8, (0.4:ℝ) :=
    Finset.sum_le_sum (fun i _ => (hX i).estimate)
  have h₂ := hμ.estimate hm
  have h₃ := hν.estimate hm
  unfold allowance at h₂ h₃
  norm_num at h₁
  linarith only [hU,h₁,h₂,h₃]

/-- A uniform error of one in the signed drift fits into the additive
constant. This permits products with small changes of step lengths. -/
def controls (m u : ℝ) : Prop := ∃ v, changes m v ∧ u ≤ v + 1

theorem controls.bound {u : ℝ} (h : controls m u) (hm : 1 ≤ m) : u ≤ log m + 16 := by
  obtain ⟨v,hv,hu⟩ := h
  linarith only [hu,hv.bound hm]

end Kpz.Profile.UniformColour.Certificate.Angular
