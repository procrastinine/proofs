module

public import Quench.Protocol.Volterra

/-!
# Variation of a constant-field propagator

Pair a free solution running backwards from the terminal point
with the perturbed solution running forwards. Self-adjointness
cancels the two copies of the logarithm in the derivative. This
proves Duhamel's formula by the ordinary real fundamental theorem
of calculus, without differentiating a noncommutative exponential
with respect to the coupling.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : Density H)

theorem State.backward_heat (t s : ℝ) (x : H) :
    HasDerivAt (fun r : ℝ => ρ.heat (↑(t-r) : ℂ) x)
      (-ρ.logOperator (ρ.heat (↑(t-s) : ℂ) x)) s := by
  have he (j : EigenIndex H) :
      HasDerivAt (fun r : ℝ => exp ((Real.log (ρ.weight j):ℂ)*(↑(t-r) : ℂ)))
        (-(Real.log (ρ.weight j):ℂ) * exp ((Real.log (ρ.weight j):ℂ)*(↑(t-s) : ℂ))) s := by
    have hd := (((hasDerivAt_id' s).const_sub t).ofReal_comp.const_mul
      (Real.log (ρ.weight j):ℂ)).cexp
    convert hd using 1
    simp only [ofReal_neg,ofReal_one]
    ring
  simp only [State.logOperator,State.heat,spectralMap_mul]
  simp only [spectralMap_apply,
    ← Finset.sum_neg_distrib,← neg_smul,← neg_mul]
  exact HasDerivAt.fun_sum fun j _ =>
    ((he j).mul_const ⟪ρ.basis j,x⟫_ℂ).smul_const _

variable [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)

theorem heatedEvolution_zero : heatedEvolution ρ hT 0 = 1 := by
  simp [heatedEvolution,State.heat_zero]

theorem heatedEvolution_deriv (a s : ℝ) (x : H) :
    HasDerivAt (fun r : ℝ => heatedEvolution ρ hT (↑(r-a) : ℂ) x)
      (-ρ.generator T (heatedEvolution ρ hT (↑(s-a) : ℂ) x)) s := by
  have ht : HasDerivAt (fun r : ℝ => -I * (↑(r-a) : ℂ)) (-I) s := by
    simpa using ((hasDerivAt_id' s).sub_const a).ofReal_comp.const_mul (-I)
  have he (r : ℝ) : complexEvolution (ρ.generator_symmetric T hT) (-I * (↑(r-a) : ℂ)) =
      heatedEvolution ρ hT (↑(r-a) : ℂ) := by
    rw [← heatedEvolution_eq,← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
  have hu := (complexEvolution_deriv (ρ.generator_symmetric T hT) _ x).scomp s ht
  rw [smul_smul,neg_mul_neg,I_mul_I,neg_smul,one_smul] at hu
  simpa only [Function.comp_def,he] using hu

theorem heatedEvolution_path (a : ℝ) :
    PathContinuous (fun r => heatedEvolution ρ hT (↑(r-a) : ℂ)) := by
  intro x
  exact continuous_iff_continuousAt.mpr fun s =>
    (heatedEvolution_deriv ρ hT a s x).continuousAt

theorem heat_pair_deriv (a t s : ℝ) (x y : H) :
    HasDerivAt (fun r : ℝ =>
      ⟪x,ρ.heat (↑(t-r) : ℂ) (heatedEvolution ρ hT (↑(r-a) : ℂ) y)⟫_ℂ)
      ⟪x,ρ.heat (↑(t-s) : ℂ) ((-T) (heatedEvolution ρ hT (↑(s-a) : ℂ) y))⟫_ℂ s := by
  have hl : ρ.logOperator.IsSymmetric := spectralMap_symmetric _ _
  have he := HasDerivAt.inner ℂ (ρ.backward_heat t s x) (heatedEvolution_deriv ρ hT a s y)
  simp only [State.generator,LinearMap.sub_apply,map_neg,map_sub,inner_neg_right,inner_neg_left,hl _ _,
    inner_sub_right,ρ.heat_symmetric _ _ _] at he
  rw [LinearMap.neg_apply,map_neg,inner_neg_right]
  convert he using 1
  ring

theorem heat_trace_deriv (A D : H →ₗ[ℂ] H) (a t s : ℝ) :
    HasDerivAt (fun r : ℝ =>
      LinearMap.trace ℂ H (A * ρ.heat (↑(t-r) : ℂ) * (heatedEvolution ρ hT (↑(r-a) : ℂ) * D)))
      (variation ρ (fun _ => -T)
        (fun r => heatedEvolution ρ hT (↑(r-a) : ℂ) * D) A t s) s := by
  simp only [variation,LinearMap.trace_eq_sum_inner _ ρ.basis,mul_apply_eq_comp,
    ← LinearMap.adjoint_inner_left A]
  exact HasDerivAt.fun_sum fun j _ =>
    heat_pair_deriv ρ hT a t s _ _

theorem heat_variation_continuous (A D : H →ₗ[ℂ] H) (a t : ℝ) :
    Continuous (variation ρ (fun _ => -T)
      (fun r => heatedEvolution ρ hT (↑(r-a) : ℂ) * D) A t) := by
  unfold variation
  simp only [LinearMap.trace_eq_sum_inner _ ρ.basis,mul_apply_eq_comp]
  apply continuous_finsetSum
  intro j _
  apply continuous_const.inner
  apply A.continuous_of_finiteDimensional.comp
  exact ρ.continuous_heat.comp
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).prodMk
      ((-T).continuous_of_finiteDimensional.comp (heatedEvolution_path ρ hT a (D (ρ.basis j)))))

theorem heat_variation (A D : H →ₗ[ℂ] H) {a t : ℝ} (ha : a ≤ t) :
    (∫ s in Ioo a t, variation ρ (fun _ => -T)
      (fun r => heatedEvolution ρ hT (↑(r-a) : ℂ) * D) A t s) =
      LinearMap.trace ℂ H (A * (heatedEvolution ρ hT (↑(t-a) : ℂ) * D)) -
      LinearMap.trace ℂ H (A * ρ.heat (↑(t-a) : ℂ) * D) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => heat_trace_deriv ρ hT A D a t s)
      ((heat_variation_continuous ρ hT A D a t).intervalIntegrable _ _)]
  simp [State.heat_zero,heatedEvolution_zero]

end Quench.Protocol
end
