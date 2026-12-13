module

public import Mbl.Sun.Prepared
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging pathwise estimates without a measurable choice of eigenbasis

A pointwise statement may have several witnesses with different error
bounds. It suffices to test its errors against all integrable lower
bounds. This formulation is stable under successive independent draws.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open MeasureTheory Filter

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μ : Measure Ω} {ν : Measure Ξ}

/-- Every integrable lower bound on the admissible errors has expectation
at most m. At each extension one can treat the entire history as fixed. -/
def MeanBound (μ : Measure Ω) (P : Ω → ℝ → Prop) (m : ℝ) : Prop :=
  ∀ f : Ω → ℝ, Integrable f μ →
    (∀ᵐ x ∂μ, ∀ a, P x a → f x ≤ a) → (∫ x, f x ∂μ) ≤ m

variable {P Q : Ω → ℝ → Prop} {m m' : ℝ}

theorem MeanBound.of_witness {g : Ω → ℝ} (hi : Integrable g μ)
    (hm : (∫ x, g x ∂μ) ≤ m) (hp : ∀ x, P x (g x)) : MeanBound μ P m := by
  intro f hf hb
  refine (integral_mono_ae hf hi ?_).trans hm
  filter_upwards [hb] with x hx using hx _ (hp x)

theorem MeanBound.mono (hp : MeanBound μ P m) (h : ∀ x a, P x a → Q x a)
    (hm : m ≤ m') : MeanBound μ Q m' := by
  intro f hf hb
  refine (hp f hf ?_).trans hm
  filter_upwards [hb] with x hx using fun a ha => hx _ (h x a ha)

/-- The price for the next draw can depend on the previous history. -/
theorem MeanBound.step [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : MeanBound μ P m) {R : Ω × Ξ → ℝ → Prop} {p : Ω → ℝ}
    (hpi : Integrable p μ) (hpm : (∫ x, p x ∂μ) ≤ m')
    (h : ∀ x a, P x a → ∃ g : Ξ → ℝ, Integrable g ν ∧
      (∫ y, g y ∂ν) ≤ p x ∧ ∀ y, R (x,y) (a + g y)) :
    MeanBound (μ.prod ν) R (m + m') := by
  intro f hf hb
  have hh := hp (fun x => (∫ y, f (x,y) ∂ν) - p x)
    (hf.integral_prod_left.sub hpi)
  rw [integral_prod _ hf]
  suffices h₁ : (∫ x, (∫ y, f (x,y) ∂ν) - p x ∂μ) ≤ m by
    rw [integral_sub hf.integral_prod_left hpi] at h₁
    linarith
  apply hh
  filter_upwards [Measure.ae_ae_of_ae_prod hb, hf.prod_right_ae] with x hx hif
  intro a ha
  obtain ⟨g, hi, hm, hg⟩ := h x a ha
  have ht : (∫ y, f (x,y) ∂ν) ≤ (∫ y, a + g y ∂ν) := by
    refine integral_mono_ae hif ((integrable_const a).add hi) ?_
    filter_upwards [hx] with y hy using hy _ (hg y)
  rw [integral_add (integrable_const a) hi, integral_const, probReal_univ, one_smul] at ht
  linarith

theorem MeanBound.scale (hp : MeanBound μ P m)
    {b : ℝ} (hb : 0 < b) {f : Ω → ℝ} (hi : Integrable f μ)
    (hf : ∀ x a, P x a → f x ≤ b * a) :
    (∫ x, f x ∂μ) ≤ b * m := by
  have hs := hp (fun x => f x / b) (hi.div_const b)
    (Eventually.of_forall fun x a ha =>
      (div_le_iff₀ hb).mpr ((hf x a ha).trans_eq (mul_comm _ _)))
  rw [integral_div, div_le_iff₀ hb, mul_comm m] at hs
  exact hs

end Mbl.Sun
