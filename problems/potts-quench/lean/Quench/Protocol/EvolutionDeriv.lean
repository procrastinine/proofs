module

public import Quench.Protocol.Evolution
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differentiating finite propagators

The finite spectral expansion gives the differential equation at
complex time. At real times, derivatives of two propagators in an
inner product cancel the common part of their generators.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem phase_deriv (a : J → ℝ) (s : ℂ) (j : J) :
    HasDerivAt (fun z => phase a z j) (-I * a j * phase a s j) s := by
  have h := ((hasDerivAt_id' s).const_mul (-I * (a j:ℂ))).cexp
  rw [mul_one,mul_comm (exp _)] at h
  exact h

theorem phaseEvolution_deriv [Fintype J] (e : OrthonormalBasis J ℂ H) (a : J → ℝ)
    (s : ℂ) (x : H) :
    HasDerivAt (fun z => spectralMap e (phase a z) x)
      (-I • spectralMap e (fun j => a j) (spectralMap e (phase a s) x)) s := by
  rw [spectralMap_mul]
  simp only [spectralMap_apply,Finset.smul_sum,← mul_smul,← mul_assoc]
  exact HasDerivAt.fun_sum fun j _ =>
    ((phase_deriv a s j).mul_const ⟪e j,x⟫_ℂ).smul_const _

variable [FiniteDimensional ℂ H] {T S : H →ₗ[ℂ] H} (hT : T.IsSymmetric) (hS : S.IsSymmetric)

theorem complexEvolution_deriv (s : ℂ) (x : H) :
    HasDerivAt (fun z => complexEvolution hT z x) (-I • T (complexEvolution hT s x)) s := by
  have he (y) : T y = spectralMap (hT.eigenvectorBasis rfl)
      (fun j => hT.eigenvalues rfl j) y := LinearMap.congr_fun (spectral_representation hT) y
  rw [he]
  exact phaseEvolution_deriv _ _ _ _

theorem evolve_deriv (t : ℝ) (x : H) :
    HasDerivAt (fun s => evolve hT s x) (-I • T (evolve hT t x)) t := by
  have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  simpa only [one_smul,Function.comp_def,evolve_apply] using
    (complexEvolution_deriv hT t x).scomp t ht

theorem evolve_overlap_deriv (t : ℝ) (x y : H) :
    HasDerivAt (fun s => ⟪evolve hT s x,evolve hS s y⟫_ℂ)
      (-I * ⟪evolve hT t x,(S-T) (evolve hS t y)⟫_ℂ) t := by
  have h := HasDerivAt.inner ℂ (evolve_deriv hT t x) (evolve_deriv hS t y)
  rw [inner_smul_right,inner_smul_left,map_neg,conj_I,neg_neg,hT _ _] at h
  rw [LinearMap.sub_apply,inner_sub_right,mul_sub,neg_mul,neg_mul,sub_neg_eq_add,← neg_mul]
  exact h

end Quench.Protocol
end
