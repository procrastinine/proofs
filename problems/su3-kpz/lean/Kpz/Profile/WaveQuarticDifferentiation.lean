module

public import Kpz.Profile.WaveFrequencyFinitePartFourier
public import Kpz.Profile.WaveQuarticKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Subtracting the quadratic term of the test

Differentiate the cosine representation twice. This identifies the
subtraction needed at the origin even when the test itself does not
vanish in a neighborhood of zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Set SchwartzMap

namespace Kpz.Profile.Quartic

open Frequency.FinitePart

variable {g H : 𝓢(ℝ,ℝ)}

private lemma cosine_integrable (g : 𝓢(ℝ,ℝ)) (u : ℝ) :
    Integrable (fun ξ => g ξ * (1-cos (u*(2*π*ξ)))) := by
  apply (g.integrable (μ := volume)).mul_bdd (c := 2) (by fun_prop)
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith only [neg_one_le_cos (u*(2*π*ξ))]

private lemma first_derivative
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ)))) (u : ℝ) :
    Integrable (fun ξ => g ξ * (2*π*ξ) * sin (u*(2*π*ξ))) ∧
    deriv H u = ∫ ξ, g ξ * (2*π*ξ) * sin (u*(2*π*ξ)) := by
  have hi : Integrable (fun ξ => |g ξ| * |2*π*ξ|) := by
    simpa only [Real.rpow_one] using integrable_moment g zero_le_one
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ξ => g ξ * (1-cos (x*(2*π*ξ))))
    (F' := fun x ξ => g ξ * (2*π*ξ) * sin (x*(2*π*ξ))) (x₀ := u) (s := univ)
    univ_mem (.of_forall fun _ => by fun_prop) (cosine_integrable g u) (by fun_prop) ?_ hi ?_
  · refine ⟨hd.1,?_⟩
    rw [show (H : ℝ → ℝ) = (fun x => ∫ ξ, g ξ * (1-cos (x*(2*π*ξ)))) from funext hg]
    exact hd.2.deriv
  · filter_upwards with ξ
    intro x _
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  · filter_upwards with ξ
    intro x _
    refine (((((hasDerivAt_id' x).mul_const (2*π*ξ)).cos).const_sub 1).const_mul
      (g ξ)).congr_deriv ?_
    ring

lemma second_derivative
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ)))) :
    Integrable (fun ξ => g ξ * (2*π*ξ)^2) ∧
    iteratedDeriv 2 H 0 = ∫ ξ, g ξ * (2*π*ξ)^2 := by
  have hi : Integrable (fun ξ => |g ξ| * |2*π*ξ|^2) := by
    simpa only [Real.rpow_two] using integrable_moment g (by norm_num : (0:ℝ) ≤ 2)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x ξ => g ξ * (2*π*ξ) * sin (x*(2*π*ξ)))
    (F' := fun x ξ => g ξ * (2*π*ξ)^2 * cos (x*(2*π*ξ))) (x₀ := 0) (s := univ)
    univ_mem (.of_forall fun _ => by fun_prop) (first_derivative hg 0).1 (by fun_prop) ?_ hi ?_
  · rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
      show deriv H = (fun x => ∫ ξ, g ξ * (2*π*ξ) * sin (x*(2*π*ξ))) from funext
        fun x => (first_derivative hg x).2]
    simpa only [zero_mul,Real.cos_zero,mul_one] using And.intro hd.1 hd.2.deriv
  · filter_upwards with ξ
    intro x _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  · filter_upwards with ξ
    intro x _
    refine ((((hasDerivAt_id' x).mul_const (2*π*ξ)).sin).const_mul
      (g ξ * (2*π*ξ))).congr_deriv ?_
    ring

theorem corrected_representation
    (hg : ∀ u : ℝ, H u = ∫ ξ, g ξ * (1-cos (u*(2*π*ξ)))) (u : ℝ) :
    iteratedDeriv 2 H 0 * u^2 / 2 - H u = ∫ ξ, g ξ * correction (u*(2*π*ξ)) := by
  obtain ⟨hi,he⟩ := second_derivative hg
  have ht (ξ : ℝ) : g ξ * correction (u*(2*π*ξ)) =
      u^2/2 * (g ξ * (2*π*ξ)^2) - g ξ * (1-cos (u*(2*π*ξ))) := by
    unfold correction
    ring
  simp only [ht]
  rw [integral_sub (hi.const_mul _) (cosine_integrable g u),integral_const_mul,he,hg]
  ring

end Kpz.Profile.Quartic
