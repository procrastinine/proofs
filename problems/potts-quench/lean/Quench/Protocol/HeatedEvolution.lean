module

public import Quench.Protocol.GibbsState

/-!
# A propagator with complex duration

Write the complex heat parameter as i times the duration. Splitting
off the Gibbs ratio leaves a normalized spectral power. The trace
bound then depends on the real heat used by this step, even for
arbitrarily large signed real durations.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H}
    (ρ : Density H) (hT : T.IsSymmetric)

def heatedEvolution (w : ℂ) :=
  exp ((Real.log (gibbsRatio ρ hT):ℂ) * w) • (gibbs ρ hT).heat w

theorem heatedEvolution_eq (z : ℂ) :
    heatedEvolution ρ hT (I*z) = complexEvolution (ρ.generator_symmetric T hT) z := by
  let e := (ρ.generator_symmetric T hT).eigenvectorBasis rfl
  apply e.toBasis.ext
  intro j
  rw [OrthonormalBasis.coe_toBasis,heatedEvolution,LinearMap.smul_apply]
  change _ • (gibbs ρ hT).heat (I*z) ((gibbs ρ hT).basis j) = spectralMap e _ (e j)
  rw [State.heat_apply,smul_smul,spectralMap_basis,← exp_add]
  have he : Real.log ((gibbs ρ hT).weight j) =
      -(ρ.generator_symmetric T hT).eigenvalues rfl j - Real.log (gibbsRatio ρ hT) := by
    rw [show (gibbs ρ hT).weight j = boltzmann ρ hT j / gibbsRatio ρ hT by rfl,
      boltzmann,Real.log_div (Real.exp_pos _).ne' (gibbsRatio_pos _ _).ne',Real.log_exp]
  rw [he,phase,ofReal_sub,ofReal_neg]
  exact congrArg (fun a => exp a • e j) (by ring)

theorem heatedEvolution_real (t : ℝ) (x : H) :
    heatedEvolution ρ hT (I*t) x = evolve (ρ.generator_symmetric T hT) t x := by
  rw [heatedEvolution_eq,evolve_apply]

theorem heatedEvolution_one :
    heatedEvolution ρ hT 1 = (gibbsRatio ρ hT:ℂ) • (gibbs ρ hT).heat 1 := by
  rw [heatedEvolution,mul_one,← ofReal_exp,Real.exp_log (gibbsRatio_pos _ _)]

theorem heatedEvolution_trace :
    LinearMap.trace ℂ H (heatedEvolution ρ hT 1) = (gibbsRatio ρ hT:ℂ) := by
  rw [heatedEvolution_one,map_smul,(gibbs_faithful ρ hT).trace_one,smul_eq_mul,mul_one]

theorem heatedEvolution_bound {w : ℂ} (hw : 0 ≤ w.re) :
    TraceBound (heatedEvolution ρ hT w) w.re (Real.exp (Real.log (gibbsRatio ρ hT) * w.re)) := by
  have he := ((gibbs_faithful ρ hT).heat_bound hw).smul
    (exp ((Real.log (gibbsRatio ρ hT):ℂ) * w))
  rw [mul_one,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at he
  exact he

theorem heatedEvolution_differentiable {w : ℂ → ℂ} {v : ℂ → H} (hw : Differentiable ℂ w)
    (hv : Differentiable ℂ v) :
    Differentiable ℂ (fun s => heatedEvolution ρ hT (w s) (v s)) := by
  have he : Differentiable ℂ (fun s => exp ((Real.log (gibbsRatio ρ hT):ℂ)*w s)) := by
    fun_prop
  exact he.smul (State.heat_differentiable _ hw hv)

theorem free_evolution (t : ℝ) (x : H) :
    evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) t x = ρ.heat (I*t) x := by
  let U := evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) t
  have hu : U.toLinearEquiv.toLinearMap = ρ.heat (I*t) := by
    apply ρ.basis.toBasis.ext
    intro j
    have h : ρ.generator 0 (ρ.basis j) = ((-Real.log (ρ.weight j):ℝ):ℂ) • ρ.basis j := by
      rw [State.generator,LinearMap.sub_apply,LinearMap.zero_apply,zero_sub,
        State.logOperator,spectralMap_basis,ofReal_neg,neg_smul]
    rw [OrthonormalBasis.coe_toBasis,State.heat_apply]
    exact (evolve_eigen (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) t h).trans
      (congrArg (fun a => exp a • ρ.basis j) (by push_cast; ring))
  exact LinearMap.congr_fun hu x

theorem inverse_free_evolution (t : ℝ) (x : H) :
    (evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) t).symm x =
      ρ.heat (-I*t) x := by
  apply (evolve (ρ.generator_symmetric 0 LinearMap.IsSymmetric.zero) t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,free_evolution,← mul_apply_eq_comp,
    ← ρ.heat_add,neg_mul,add_neg_cancel,ρ.heat_zero]
  rfl

end Quench.Protocol
end
