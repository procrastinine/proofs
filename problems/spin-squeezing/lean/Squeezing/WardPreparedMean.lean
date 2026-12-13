module

public import Squeezing.WardPrepared

@[expose] public section

/-!
# Cauchy–Schwarz for the prepared ensemble

The estimate applies before taking real parts, and thus also to complex
charged observables. It gives stability of both means and covariances
under approximation in the seminorm of the prepared ensemble.
-/

noncomputable section
namespace Squeezing.Ward
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry Conjecture Mixed MixedNoise
open scoped InnerProductSpace

variable {N : ℕ} {A B σ : Op N}

theorem hs_inner (A B : Op N) :
    ‖basisTrace (star A * B)‖ ≤ hs A * hs B := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [trace_basis _ b]
  simp only [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    norm_inner_le_norm (𝕜:=ℂ) (A (b i)) (B (b i))).trans ?_)
  apply (sq_le_sq₀ (by positivity) (mul_nonneg hs_nonneg hs_nonneg)).mp
  rw [mul_pow,hs_basis b,hs_basis b]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem prepared_trace (h : 0 ≤ σ) :
    ‖basisTrace (σ*(star A * B))‖ ≤ prepared σ A * prepared σ B := by
  obtain ⟨V,he,hv⟩ := prepared_factor h
  rw [hv,hv,he,mul_assoc,cyclic]
  have hh := hs_inner (A*V) (B*V)
  rw [star_mul] at hh
  simpa only [mul_assoc] using! hh

theorem prepared_inner (h : 0 ≤ σ) :
    |mean σ (star A * B)| ≤ prepared σ A * prepared σ B :=
  (Complex.abs_re_le_norm _).trans (prepared_trace h)

theorem prepared_mean (h : 0 ≤ σ) (ht : basisTrace σ = 1) :
    |mean σ A| ≤ prepared σ A := by
  have hh := prepared_inner (A:=1) (B:=A) h
  rw [star_one,one_mul,prepared_one ht,one_mul] at hh
  exact hh

theorem prepared_reverse (h : 0 ≤ σ) :
    |prepared σ A - prepared σ B| ≤ prepared σ (A-B) := by
  obtain ⟨V,_,hv⟩ := prepared_factor h
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  rw [hv,hv,hv,sub_mul,hs_columns b,hs_columns b,hs_columns b]
  exact abs_norm_sub_norm_le (hsColumns b (A*V)) (hsColumns b (B*V))

theorem prepared_change (h : 0 ≤ σ) (ht : basisTrace σ = 1) :
    |mean σ A - mean σ B| ≤ prepared σ (A-B) := by
  rw [←mean_sub]
  exact prepared_mean h ht

end Squeezing.Ward
