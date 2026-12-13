module

public import Quench.Thermal.Limit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# From imaginary time to the cosine spectrum

A unit spectral mass at energy E produces a nonnegative kernel on the
circle with integral one, including at E = 0. This normalization gives
the absolute integrability needed to pass from a single energy to an
arbitrary finite positive spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real

namespace Quench.Thermal

def circle := volume.restrict (Ioc (0:ℝ) (2*π))

def kuboScale (E : ℝ) := if E = 0 then (2*π)⁻¹ else E / (2*sinh (π*E))

def kubo (E θ : ℝ) := kuboScale E * cosh ((π-θ)*E)

def equilibrium (μ : Measure ℝ) (θ : ℝ) := ∫ E, kubo E θ ∂μ

def coefficient (g : ℝ → ℝ) (m : ℕ) := ∫ θ, g θ * cos (m*θ) ∂circle

theorem kubo_nonneg (E θ : ℝ) : 0 ≤ kubo E θ := by
  refine mul_nonneg ?_ (cosh_pos _).le
  rcases lt_trichotomy E 0 with h|rfl|h
  · rw [kuboScale,ite_eq_right h.ne]
    exact div_nonneg_of_nonpos h.le
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos pi_pos.le h.le)))
  · rw [kuboScale,ite_eq_left rfl]
    positivity
  · rw [kuboScale,ite_eq_right h.ne']
    exact div_nonneg h.le (mul_nonneg zero_le_two (sinh_nonneg_iff.mpr (mul_nonneg pi_pos.le h.le)))

theorem kubo_measurable : Measurable (Function.uncurry kubo) := by
  have hm : Measurable kuboScale := by
    unfold kuboScale
    exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)
  exact (hm.comp measurable_fst).mul (show Measurable (fun p : ℝ × ℝ => cosh ((π-p.2)*p.1)) by
    fun_prop)

private def primitive (E m θ : ℝ) :=
    (-E * sinh ((π-θ)*E)) * cos (m*θ) + (m * cosh ((π-θ)*E)) * sin (m*θ)

private theorem primitive_deriv (E m θ : ℝ) :
    HasDerivAt (primitive E m) ((E^2 + m^2) * (cosh ((π-θ)*E) * cos (m*θ))) θ := by
  have hf := ((hasDerivAt_id' θ).const_sub π).mul_const E
  have hg := (hasDerivAt_id' θ).const_mul m
  convert ((hf.sinh.const_mul (-E)).mul hg.cos).add ((hf.cosh.const_mul m).mul hg.sin) using 1
  · rfl
  · ring

private theorem cosh_harmonic (E : ℝ) (m : ℕ) :
    (E^2 + (m:ℝ)^2) * (∫ θ, cosh ((π-θ)*E) * cos (m*θ) ∂circle) =
      2*E*sinh (π*E) := by
  rw [circle,← integral_const_mul,← intervalIntegral.integral_of_le (by positivity)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive E m)
    (fun θ _ => primitive_deriv E m θ) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs : sin (m*(2*π)) = 0 := by simpa using sin_nat_mul_two_pi_sub 0 m
  simp only [primitive,show π-2*π = -π by ring,neg_mul,sinh_neg,hs,cos_nat_mul_two_pi,
    mul_zero,sub_zero,cos_zero,sin_zero]
  ring

theorem kubo_harmonic (E : ℝ) (m : ℕ) : coefficient (kubo E) m = kernel m E := by
  by_cases he : E = 0 ∧ m = 0
  · obtain ⟨rfl,rfl⟩ := he
    simp only [coefficient,circle,kubo,kuboScale,ite_true,mul_zero,cosh_zero,Nat.cast_zero,
      zero_mul,cos_zero,mul_one,kernel]
    rw [← intervalIntegral.integral_of_le (by positivity),intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have hp : 0 < E^2 + (m:ℝ)^2 := by
    by_cases h : E = 0
    · have hm : m ≠ 0 := fun hm => he ⟨h,hm⟩
      positivity
    · positivity
  simp only [coefficient,kubo,mul_assoc,integral_const_mul]
  apply mul_left_cancel₀ hp.ne'
  rw [mul_left_comm,cosh_harmonic]
  have hs : kuboScale E * (2 * E * sinh (π*E)) = E^2 := by
    by_cases h : E = 0
    · simp [h]
    rw [kuboScale,ite_eq_right h]
    have hn := sinh_ne_zero.mpr (mul_ne_zero pi_pos.ne' h)
    field_simp
  rw [hs,kernel]
  by_cases h : m = 0
  · simp [h]
  · rw [ite_eq_right h,mul_div_cancel₀ _ hp.ne']

theorem kubo_normalized (E : ℝ) : (∫ θ, kubo E θ ∂circle) = 1 := by
  simpa [coefficient,kernel] using kubo_harmonic E 0

instance : IsFiniteMeasure circle := by
  unfold circle
  exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem kubo_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry kubo) (μ.prod circle) := by
  refine (integrable_prod_iff kubo_measurable.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine ae_of_all _ fun E => ?_
    exact (Continuous.intervalIntegrable
      (show Continuous (kubo E) by unfold kubo;fun_prop) 0 (2*π)).1
  · simp only [Function.uncurry,Real.norm_of_nonneg (kubo_nonneg _ _),kubo_normalized]
    exact integrable_const _

theorem equilibrium_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (equilibrium μ) circle := (kubo_integrable μ).integral_prod_right

theorem equilibrium_coefficient (μ : Measure ℝ) [IsFiniteMeasure μ] (m : ℕ) :
    coefficient (equilibrium μ) m = reading μ m := by
  have hi : Integrable (Function.uncurry fun E θ => kubo E θ * cos (m*θ)) (μ.prod circle) :=
    (kubo_integrable μ).mul_bdd (show AEStronglyMeasurable
        (fun p : ℝ × ℝ => cos (m*p.2)) (μ.prod circle) by fun_prop)
      (ae_of_all _ fun _ => abs_cos_le_one _)
  have h := integral_integral_swap hi
  simp only [integral_mul_const] at h
  have hc (E : ℝ) : (∫ θ, kubo E θ * cos (m*θ) ∂circle) = kernel m E := kubo_harmonic _ _
  simp only [hc] at h
  exact h.symm

theorem equilibrium_criterion {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [Nonempty X] {σ : ℕ → X → FiniteMeasure ℝ} {F : X × ℝ → ℝ}
    (hc : Continuous F) (ht : ∀ κ, Trace (fun t => F (κ,t))) :
    (∀ (k : ℕ → X) (κ : X), Tendsto k atTop (𝓝 κ) → ∀ m,
      Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop
        (𝓝 (harmonic (fun t => F (κ,t)) m))) ↔
      LocallyUniform (fun i y => cosine (σ i y.1) y.2) F := by
  simp only [equilibrium_coefficient]
  exact mode_limit_iff hc ht

end Quench.Thermal
end
