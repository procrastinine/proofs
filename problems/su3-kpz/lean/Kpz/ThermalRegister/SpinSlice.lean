import Kpz.ThermalRegister.SpinDegrees

/-!
# The adjoint polynomial on a fixed grade

Taking the trace over the negative grade converts the polynomial
test for the positive band into a linear and a quadratic form
in the register generators.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

def sliceLinear (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (p : One N) :=
  ∑ a, trace (B.T a * p) • A.T a

def sliceQuadratic (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (p : One N) :=
  ∑ a, ∑ b, trace (B.T a * B.T b * p) • (A.T a * A.T b)

def slice (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (p : One N) (s : ℝ) :=
  sliceQuadratic A B p + (s:ℂ) • sliceLinear A B p

lemma slice_kron (hh : pᴴ=p) (hi : p*p=p) (U V : Matrix α α ℂ) (D : One N) :
    pairing (U ⊗ₖ p) ((V ⊗ₖ D)*(U ⊗ₖ p)) = trace (D*p) * pairing U (V*U) := by
  rw [pairing,pairing,conjTranspose_kronecker,hh,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.trace_kronecker,Matrix.trace_mul_comm p (D*p),Matrix.mul_assoc D,hi,mul_comm]

theorem slice_test (hh : pᴴ=p) (hi : p*p=p)
    (A : Rep S.𝔤 α) (B : Rep S.𝔤 (Fin N)) (s : ℝ) (U : Matrix α α ℂ) :
    ip (U ⊗ₖ p) (testMatrix A B s * (U ⊗ₖ p)) = ip U (slice A B p s * U) := by
  have ht : pairing (U ⊗ₖ p) ((pairX A B*pairX A B) * (U ⊗ₖ p)) =
      pairing U (sliceQuadratic A B p * U) := by
    rw [pairX,Finset.sum_mul,Finset.sum_mul,pairing_sum',sliceQuadratic,
      Finset.sum_mul,pairing_sum']
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul,pairing_sum',Finset.sum_mul,pairing_sum']
    exact sum_congr rfl fun j _ => by
      rw [← mul_kronecker_mul,slice_kron hh hi,smul_mul_assoc,pairing_smul']
  have hl : pairing (U ⊗ₖ p) (pairX A B * (U ⊗ₖ p)) =
      pairing U (sliceLinear A B p * U) := by
    rw [pairX,Finset.sum_mul,pairing_sum',sliceLinear,Finset.sum_mul,pairing_sum']
    exact sum_congr rfl fun i _ => by
      rw [slice_kron hh hi,smul_mul_assoc,pairing_smul']
  rw [testMatrix,slice,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,ip_add_right,
    ip_add_right,ip_scale',ip_scale',ip,ip,ip,ip,ht,hl]

theorem slice_upper {I : Type} [Fintype I] {Q : PairSpectrum A B I} {D : ℝ} {g : I → ℤ}
    (hh : pᴴ=p) (hi : p*p=p)
    (h₀ : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (h₂ : ∀ j, |Q.x j - (g j:ℝ)*s| ≤ D)
    (hd : 0 ≤ D) (hs : 4*D ≤ s) (U : Matrix α α ℂ) :
    ip U (slice A B p s * U) ≤ 2*s^2 * hn (band Q g 1 * (U ⊗ₖ p))^2 +
      4*D*s * (hn U^2 * hn p^2) := by
  have ht := positive_test Q g h₀ h₂ hd hs (U ⊗ₖ p)
  rw [slice_test hh hi,hn_kron] at ht
  exact ht

end Casimir

end Kpz.ThermalRegister
