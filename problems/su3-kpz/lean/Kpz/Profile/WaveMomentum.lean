import Kpz.Profile.WaveOrthogonality

/-!
# Identifying the momentum law from all translates

The monomials on the circle determine a finite measure by density in
the continuous functions. Taking the principal argument returns to the
half-open interval used for the momentum coordinate.
-/
noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


private def circleIntegral (μ : Measure TT) [IsProbabilityMeasure μ] :
    C(TT,ℂ) →L[ℂ] ℂ :=
  let h (f : C(TT,ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(TT,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (h f) (h g)
      map_smul' := fun z f => integral_const_mul z f }
  L.mkContinuous 1 (by
    intro f
    rw [one_mul]
    exact (norm_integral_le_of_norm_le (integrable_const ‖f‖)
      (.of_forall (fun x => f.norm_coe_le_norm x))).trans_eq (by simp))

theorem circle_measure_unique {μ ν : Measure TT}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ j : ℤ, (∫ θ, fourier j θ ∂μ) = ∫ θ, fourier j θ ∂ν) : μ = ν := by
  let L := circleIntegral μ - circleIntegral ν
  have hi : Submodule.span ℂ (Set.range (@fourier (2*π))) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mpr (h j)
  have hz := Submodule.topologicalClosure_minimal _ hi L.isClosed_ker
  rw [span_fourier_closure_eq_top] at hz
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : C(TT,ℂ) := ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have he : (∫ x, (f x : ℂ) ∂μ) - (∫ x, (f x : ℂ) ∂ν) = 0 :=
    hz (show F ∈ (⊤ : Submodule ℂ C(TT,ℂ)) from trivial)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  exact Complex.ofReal_injective (sub_eq_zero.mp he)

private def toAngle (k : ℝ) : TT := k

private lemma toAngle_measurable : Measurable toAngle :=
  (AddCircle.continuous_mk' (2*π)).measurable

private def angleArgument (θ : TT) := Complex.arg (fourier 1 θ)

private lemma recover_angle {μ : Measure ℝ} (h : ∀ᵐ k ∂μ, k ∈ Ioc (-π) π) :
    (μ.map toAngle).map angleArgument = μ := by
  have hm : Measurable angleArgument :=
    Complex.measurable_arg.comp (fourier 1).continuous.measurable
  rw [Measure.map_map hm toAngle_measurable]
  have he : (angleArgument ∘ toAngle) =ᵐ[μ] id := by
    filter_upwards [h] with k hk
    simp only [Function.comp_apply,angleArgument,toAngle,fourier_coe_eq_ph,Fibre.ph,
      Int.cast_one,mul_one,Complex.exp_mul_I]
    exact Complex.arg_cos_add_sin_mul_I hk
  rw [Measure.map_congr he,Measure.map_id]

theorem brillouin_of_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ᵐ k ∂μ, k ∈ Ioc (-π) π)
    (hm : ∀ j : ℤ, (∫ k, Fibre.ph k j ∂μ) = if j = 0 then 1 else 0) :
    μ = brillouin := by
  have hb : ∀ᵐ k ∂brillouin, k ∈ Ioc (-π) π := by
    apply Measure.ae_smul_measure
    exact ae_restrict_mem measurableSet_Ioc
  have hi (ν : Measure ℝ) (j : ℤ) :
      (∫ θ, fourier j θ ∂ν.map toAngle) = ∫ k, Fibre.ph k j ∂ν := by
    rw [integral_map toAngle_measurable.aemeasurable (fourier j).continuous.aestronglyMeasurable]
    simp only [toAngle,fourier_coe_eq_ph]
  have he : μ.map toAngle = brillouin.map toAngle := by
    let : IsProbabilityMeasure (μ.map toAngle) := (Measure.isProbabilityMeasure_map_iff
      toAngle_measurable.aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure (brillouin.map toAngle) := (Measure.isProbabilityMeasure_map_iff
      toAngle_measurable.aemeasurable).mpr inferInstance
    apply circle_measure_unique
    intro j
    rw [hi,hi,hm]
    have H := brillouin_orthogonal j 0
    simp only [neg_zero,Fibre.ph_zero,mul_one] at H
    simpa only [eq_comm (a := (0:ℤ))] using H.symm
  exact (recover_angle h).symm.trans
    ((congrArg (fun ν => ν.map angleArgument) he).trans (recover_angle hb))

end Kpz.Profile.Cut
