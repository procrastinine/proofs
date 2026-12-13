module

public import Quench.Kubo.Evolution
public import Quench.Protocol.TraceBounds
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Complex powers of the Gibbs factor as trace Hölder factors
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y : Matrix I I ℂ} {A B : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

theorem trace_euclidean (X : Matrix I I ℂ) : LinearMap.trace ℂ V (toEuclideanLin X) = trace X :=
  trace_toLin_eq _ (EuclideanSpace.basisFun I ℂ).toBasis

theorem exponential_spectrum (hX : X.IsHermitian) :
    ∃ (e : OrthonormalBasis (EigenIndex V) ℂ V) (d : EigenIndex V → ℝ),
      (∀ z : ℂ, ∀ j, toEuclideanLin (exp (z • X)) (e j) =
        Complex.exp (z*d j) • e j) ∧
      trace (exp X) = ↑(∑ j, Real.exp (d j)) := by
  have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr hX
  let e := h.eigenvectorBasis rfl
  let d := h.eigenvalues rfl
  have he (z : ℂ) (j : EigenIndex V) :
      toEuclideanLin (exp (z • X)) (e j) = Complex.exp (z*d j) • e j := by
    have h₁ : X *ᵥ (e j).ofLp = (d j : ℂ) • (e j).ofLp :=
      congrArg WithLp.ofLp (h.apply_eigenvectorBasis rfl j)
    have h₂ : (z • X) *ᵥ (e j).ofLp = (z*d j) • (e j).ofLp := by
      rw [smul_mulVec,h₁,smul_smul]
    exact WithLp.ofLp_injective 2 (complex_exp_eigen h₂)
  refine ⟨e,d,he,?_⟩
  rw [← trace_euclidean,LinearMap.trace_eq_sum_inner _ e,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  have h₁ := he 1 j
  rw [one_smul,one_mul] at h₁
  rw [h₁,inner_smul_right,OrthonormalBasis.inner_eq_ite,ite_eq_left rfl,
    mul_one,Complex.ofReal_exp]

theorem trace_gibbs_factor (hX : X.IsHermitian) (ha : 0 < A)
    (h : (trace (exp X)).re ≤ A) (hz : 0 ≤ z.re) :
    TraceBound (toEuclideanLin (exp (z • X))) z.re (Real.exp (Real.log A * z.re)) := by
  obtain ⟨e,d,he,ht⟩ := exponential_spectrum hX
  rw [ht,Complex.ofReal_re] at h
  let P : PowerFactor V := {
    basis := e
    weight := fun j => Real.exp (d j) / A
    unit := fun _ => 1
    nonnegative := fun _ => by positivity
    mass := by rw [← sum_div,div_le_iff₀ ha,one_mul]; exact h
    bound := fun _ => by simp }
  have hp : toEuclideanLin (exp (z • X)) =
      Complex.exp (↑(Real.log A)*z) • P.op z := by
    apply e.toBasis.ext
    intro j
    change toEuclideanLin (exp (z • X)) (e j) = Complex.exp (↑(Real.log A)*z) • P.op z (P.basis j)
    rw [he,PowerFactor.op,spectralMap_basis,smul_smul]
    refine congrArg (· • e j) ?_
    simp only [P,PowerFactor.coeff,ne_of_gt (by positivity : 0 < Real.exp (d j)/A),
      ite_false,one_mul,← Complex.exp_add,Real.log_div (Real.exp_pos _).ne' ha.ne',
      Real.log_exp,Complex.ofReal_sub]
    congr 1
    ring
  have h₁ := (TraceBound.factor P hz).smul (Complex.exp (↑(Real.log A)*z))
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,mul_one] at h₁
  exact hp.symm ▸ h₁

theorem trace_matrix_bound (h : TraceBound (toEuclideanLin X) 1 A) : ‖trace X‖ ≤ A := by
  rw [← trace_euclidean]
  exact h.trace

end Quench.Potts.Kubo
end
