module

public import Quench.Protocol.ThermalWords

/-!
# Constructing a Gibbs shift by the spectral theorem

The pressure ratio is the sum of Boltzmann weights in a basis
diagonalizing the controlled generator. Normalizing those weights
gives a faithful state and the exact change of its logarithm.
The construction includes arbitrary real source strengths.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H}
    (ρ : Density H) (hT : T.IsSymmetric)

def boltzmann (j : EigenIndex H) :=
  Real.exp (-(ρ.generator_symmetric T hT).eigenvalues rfl j)

def gibbsRatio := ∑ j, boltzmann ρ hT j

theorem gibbsRatio_pos : 0 < gibbsRatio ρ hT := by
  obtain ⟨j,hj,_⟩ := (Finset.sum_pos_iff_of_nonneg
    (s := Finset.univ) (fun i _ => ρ.nonnegative i)).mp (by rw [ρ.mass]; norm_num)
  exact Finset.sum_pos' (fun _ _ => (Real.exp_pos _).le) ⟨j,hj,Real.exp_pos _⟩

def gibbs : Density H where
  basis := (ρ.generator_symmetric T hT).eigenvectorBasis rfl
  weight j := boltzmann ρ hT j / gibbsRatio ρ hT
  nonnegative _ := (div_pos (Real.exp_pos _) (gibbsRatio_pos _ _)).le
  mass := by rw [← Finset.sum_div]; exact div_self (gibbsRatio_pos _ _).ne'

theorem gibbs_faithful : (gibbs ρ hT).Faithful :=
  fun _ => div_pos (Real.exp_pos _) (gibbsRatio_pos _ _)

theorem gibbs_log :
    (gibbs ρ hT).logOperator =
      -ρ.generator T - (Real.log (gibbsRatio ρ hT):ℂ) • LinearMap.id := by
  let e := (ρ.generator_symmetric T hT).eigenvectorBasis rfl
  apply e.toBasis.ext
  intro i
  have he : ρ.generator T (e i) =
      ((ρ.generator_symmetric T hT).eigenvalues rfl i:ℂ) • e i := by
    simpa only [e,RCLike.ofReal_eq_complex_ofReal] using
      (ρ.generator_symmetric T hT).apply_eigenvectorBasis rfl i
  rw [OrthonormalBasis.coe_toBasis,LinearMap.sub_apply,LinearMap.neg_apply,he,
    LinearMap.smul_apply,LinearMap.id_apply]
  change spectralMap e (fun j => (Real.log (boltzmann ρ hT j / gibbsRatio ρ hT):ℂ)) (e i) = _
  rw [spectralMap_basis,boltzmann,Real.log_div (Real.exp_pos _).ne' (gibbsRatio_pos _ _).ne',
    Real.log_exp,ofReal_sub,ofReal_neg,sub_smul,neg_smul]

theorem gibbs_shift : GibbsShift ρ (gibbs ρ hT) T (-1) (gibbsRatio ρ hT) where
  faithful := gibbs_faithful _ _
  positive := gibbsRatio_pos _ _
  change x := by
    have he := congrArg (fun A : H →ₗ[ℂ] H => (⟪x,A x⟫_ℂ).re) (gibbs_log ρ hT)
    simp only [State.generator,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
      LinearMap.id_apply,inner_sub_right,inner_neg_right,inner_smul_right,State.logOperator,
      spectralMap_real,ofReal_re,sub_re,neg_re,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← ofReal_pow,← ofReal_mul] at he
    unfold State.logForm
    linarith

def rescale (T : H →ₗ[ℂ] H) (s : ℝ) := (s:ℂ) • T

omit [FiniteDimensional ℂ H] in
include hT in
theorem rescale_symmetric (s : ℝ) : (rescale T s).IsSymmetric :=
  hT.smul (show conj (s:ℂ) = s from conj_ofReal _)

theorem gibbs_rescale (s : ℝ) :
    GibbsShift ρ (gibbs ρ (rescale_symmetric hT (-s))) T s
      (gibbsRatio ρ (rescale_symmetric hT (-s))) where
  faithful := gibbs_faithful _ _
  positive := gibbsRatio_pos _ _
  change x := by
    rw [(gibbs_shift ρ (rescale_symmetric hT (-s))).change,
      show rescale T (-s) x = ((-s:ℝ):ℂ) • T x by rfl,
      inner_smul_right,mul_re,ofReal_re,ofReal_im]
    ring

end Quench.Protocol
end
