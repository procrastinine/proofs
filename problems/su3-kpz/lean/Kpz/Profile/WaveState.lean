module

public import Kpz.Profile.WaveGelfand

/-!
# The spectral measure of a vector

For a representation of continuous functions, matrix elements at a
fixed vector give a positive linear functional. Riesz representation
provides the scalar measure and identifies the Hilbert norm on the
cyclic space with the L² norm of its continuous functions.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


def realLift (f : C_c(X,ℝ)) : C(X,ℂ) :=
  ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩

variable (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H)

def vectorFunctional : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪e,ρ (realLift f) e⟫_ℂ).re
  map_add' f g := by
    have h : realLift (f+g) = realLift f + realLift g := by
      ext x
      exact Complex.ofReal_add _ _
    rw [h,map_add,add_apply,inner_add_right,Complex.add_re]
  map_smul' z f := by
    have h : realLift (z • f) = (z : ℂ) • realLift f := by
      ext x
      exact Complex.ofReal_mul _ _
    rw [h,map_smul,smul_apply,inner_smul_right,Complex.re_ofReal_mul]
    rfl

def positiveFunctional : C_c(X,ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (vectorFunctional ρ e) (by
    intro f hf
    let g : C(X,ℂ) := ⟨fun x => (Real.sqrt (f x) : ℂ),by fun_prop⟩
    have he : realLift f = star g * g := by
      ext x
      change (f x : ℂ) = conj (↑(Real.sqrt (f x))) * ↑(Real.sqrt (f x))
      rw [Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hf x)]
    change 0 ≤ (⟪e,ρ (realLift f) e⟫_ℂ).re
    rw [he,map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ) (x := ρ g e))

def cyclicLaw : Measure X := RealRMK.rieszMeasure (positiveFunctional ρ e)

omit [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem realLift_star (f : C_c(X,ℝ)) : star (realLift f) = realLift f := by
  ext x
  exact Complex.conj_ofReal _

private theorem integral_realLift (f : C_c(X,ℝ)) :
    ∫ x, realLift f x ∂cyclicLaw ρ e = ⟪e,ρ (realLift f) e⟫_ℂ := by
  have h := RealRMK.integral_rieszMeasure (positiveFunctional ρ e) f
  change (∫ x, f x ∂cyclicLaw ρ e) = (⟪e,ρ (realLift f) e⟫_ℂ).re at h
  change (∫ x, (f x : ℂ) ∂cyclicLaw ρ e) = _
  rw [integral_complex_ofReal,h,← Complex.conj_eq_iff_re,inner_conj_symm]
  have hs : star (ρ (realLift f)) = ρ (realLift f) := by rw [← map_star,realLift_star]
  conv_lhs => rw [← hs,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

theorem integral_cyclicLaw (f : C(X,ℂ)) :
    ∫ x, f x ∂cyclicLaw ρ e = ⟪e,ρ f e⟫_ℂ := by
  let a : C_c(X,ℝ) := ⟨⟨fun x => (f x).re,by fun_prop⟩,HasCompactSupport.of_compactSpace _⟩
  let b : C_c(X,ℝ) := ⟨⟨fun x => (f x).im,by fun_prop⟩,HasCompactSupport.of_compactSpace _⟩
  have he : f = realLift a + Complex.I • realLift b := by
    ext x
    change f x = ↑(f x).re + Complex.I * ↑(f x).im
    rw [mul_comm,Complex.re_add_im]
  let : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  have hi (g : C(X,ℂ)) : Integrable g (cyclicLaw ρ e) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [he,map_add,map_smul,add_apply,smul_apply,
    inner_add_right,inner_smul_right,← integral_realLift,← integral_realLift,
    ← integral_const_mul,← integral_add (hi _) ((hi _).const_mul _)]
  rfl

theorem cyclicLaw_probability (hn : ‖e‖ = 1) : IsProbabilityMeasure (cyclicLaw ρ e) := by
  have h := integral_cyclicLaw ρ e 1
  simp only [ContinuousMap.one_apply,integral_const,Complex.real_smul,mul_one,
    map_one,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hn] at h
  exact isProbabilityMeasure_iff_real.mpr (by simpa using congrArg Complex.re h)

theorem cyclicLaw_inner [IsProbabilityMeasure (cyclicLaw ρ e)] (f g : C(X,ℂ)) :
    ⟪ContinuousMap.toLp 2 (cyclicLaw ρ e) ℂ f,
      ContinuousMap.toLp 2 (cyclicLaw ρ e) ℂ g⟫_ℂ = ⟪ρ f e,ρ g e⟫_ℂ := by
  have h := integral_cyclicLaw ρ e (star f * g)
  rw [map_mul,map_star,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right] at h
  rw [← h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) _ (𝕜 := ℂ) f,
    ContinuousMap.coeFn_toLp (p := 2) _ (𝕜 := ℂ) g] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]
  rfl

end Kpz.Profile.Cut
