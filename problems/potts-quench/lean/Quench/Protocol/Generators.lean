module

public import Quench.Protocol.Switches

/-!
# Reference generators and conserved fields

In units of inverse temperature the free generator differs from
the negative logarithm of the reference density by a scalar. During
a constant step any unitary commuting with the controlled generator
conserves relative entropy plus field expectation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis J ℂ H) (z : J → ℂ) (w : J → ℝ)

def spectralMap := ∑ j, z j • (InnerProductSpace.rankOne ℂ (e j) (e j)).toLinearMap

theorem spectralMap_apply (x : H) :
    spectralMap e z x = ∑ j, (z j * ⟪e j,x⟫_ℂ) • e j := by
  simp [spectralMap,LinearMap.sum_apply,InnerProductSpace.rankOne_apply,mul_smul]

theorem spectralMap_basis (j : J) : spectralMap e z (e j) = z j • e j := by
  classical
  simp [spectralMap_apply,e.inner_eq_ite]

theorem spectralMap_inner (x y : H) :
    ⟪x,spectralMap e z y⟫_ℂ = ∑ j, z j * ⟪x,e j⟫_ℂ * ⟪e j,y⟫_ℂ := by
  simp only [spectralMap_apply,inner_sum,inner_smul_right]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spectralMap_real (x : H) :
    ⟪x,spectralMap e (fun j => w j) x⟫_ℂ = (spectralForm e w x : ℂ) := by
  rw [spectralMap_inner,spectralForm,ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,← inner_conj_symm (𝕜 := ℂ) (e j) x,Complex.mul_conj',ofReal_mul,ofReal_pow]

theorem spectralMap_symmetric : (spectralMap e (fun j => w j)).IsSymmetric := by
  intro x y
  rw [← inner_conj_symm (𝕜 := ℂ) _ y,spectralMap_inner,spectralMap_inner,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,conj_ofReal,inner_conj_symm,inner_conj_symm]
  ring

namespace State

variable (ρ σ : State J H) (T : H →ₗ[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)

def logOperator := spectralMap ρ.basis (fun j => Real.log (ρ.weight j))

def generator := T - ρ.logOperator

def evolve : State J H where
  basis := σ.basis.map U
  weight := σ.weight
  nonnegative := σ.nonnegative
  mass := σ.mass

theorem generator_symmetric (hT : T.IsSymmetric) : (ρ.generator T).IsSymmetric :=
  hT.sub (spectralMap_symmetric _ _)

theorem expect_sub (S : H →ₗ[ℂ] H) : σ.expect (T-S) = σ.expect T - σ.expect S := by
  simp only [expect,mean,LinearMap.sub_apply,inner_sub_right,sub_re,mul_sub,Finset.sum_sub_distrib]

theorem expect_logOperator : σ.expect ρ.logOperator = σ.logMean ρ := by
  rw [expect,← σ.mean_logForm ρ]
  simp only [logOperator,logForm,spectralMap_real,ofReal_re]

theorem relative_add_expect :
    σ.relative ρ + σ.expect T = σ.logMean σ + σ.expect (ρ.generator T) := by
  rw [relative,generator,σ.expect_sub,ρ.expect_logOperator]
  ring

theorem evolve_logMean : (σ.evolve U).logMean (σ.evolve U) = σ.logMean σ := by
  simp only [logMean,diagonal_eigen]
  rfl

theorem evolve_expect (h : Function.Commute T U) : (σ.evolve U).expect T = σ.expect T := by
  simp only [expect,mean,evolve,OrthonormalBasis.map_apply,h _,U.inner_map_map]

theorem conservation (h : Function.Commute (ρ.generator T) U) :
    (σ.evolve U).relative ρ + (σ.evolve U).expect T = σ.relative ρ + σ.expect T := by
  rw [relative_add_expect,relative_add_expect,σ.evolve_logMean,σ.evolve_expect _ _ h]

end State

end Quench.Protocol
end
