module

public import Quench.Potts.RowMiddle
public import Quench.Potts.RowCalibration
public import Quench.Potts.RowRotation
public import Mathlib.LinearAlgebra.Trace

/-!
# Exact sums over a common eigenbasis of the paired rows and heat kernels
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n m : ℕ} {l : ℝ}
  {P : Bulk l} (D : Calibrated C P) (Ω : Vacuum (finRotate n) C) {z : ℂ}

/-- The eigenlines with multiplicity. The basis is in configuration
coordinates so traces can be taken directly on the finite matrices. -/
structure RowSpectrum (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) where
  basis : Module.Basis (Fin n → C) ℂ ((Fin n → C) → ℂ)
  line : (Fin n → C) → RowLine C (finRotate n)
  vec : ∀ i, (line i).v = basis i

theorem row_spectrum (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) :
    Nonempty (RowSpectrum C n) := by
  obtain ⟨b,hb⟩ := row_basis (finRotate n) (Equiv.refl C)
  choose L hL _ using hb
  exact ⟨⟨b.toBasis.map (WithLp.linearEquiv 2 ℂ _),L,fun i => by
    rw [Module.Basis.map_apply,OrthonormalBasis.coe_toBasis]
    exact hL i⟩⟩

/-- The bulk factor depends on the area and is unchanged by rotation. -/
def rectangleTrace (C : Type*) [Fintype C] [DecidableEq C] (P : Bulk l) (n m : ℕ) (z : ℂ) :=
  ‖trace (barePair C n l z ^ m)‖ * exp (-(2 * (n:ℝ) * m) * (P.φ z).re)

theorem rectangle_rotate (C : Type*) [Fintype C] [DecidableEq C] (P : Bulk l)
    (hn : 0 < n) (hm : 0 < m) (z : ℂ) :
    rectangleTrace C P n m z = rectangleTrace C P m n z := by
  rw [rectangleTrace,rectangleTrace,barePair_rotate C hn hm]
  ring_nf

namespace RowSpectrum

variable (S : RowSpectrum C n)

omit [Nonempty C] in
theorem eigen_trace {A : Matrix (Fin n → C) (Fin n → C) ℂ} (c : (Fin n → C) → ℂ)
    (h : ∀ i, A *ᵥ (S.line i).v = c i • (S.line i).v) :
    trace A = ∑ i, c i := by
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℂ S.basis,Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,LinearMap.toMatrix_apply,Matrix.toLin'_apply,← S.vec,h,S.vec,map_smul]
  simp

theorem heat_trace (l t : ℝ) :
    trace (heat (finRotate n) Ω.energy (t / velocity l) (C := C)) =
      ∑ i, exp (-(t*(S.line i).gap Ω l)) := by
  apply Complex.ofReal_injective
  have he := S.eigen_trace _ (fun i => (S.line i).heat_action Ω l t)
  simpa [Matrix.trace] using he

include D in
theorem raw_trace (m : ℕ) (hz : z.re = 1/2) :
    trace (barePair C n l z ^ m) =
      ((∑ i, ‖(S.line i).entireValue l z‖^(2*m):ℝ):ℂ) := by
  rw [Complex.ofReal_sum]
  apply S.eigen_trace
  intro i
  rw [pow_mul,Complex.ofReal_pow,← (S.line i).entire_paired D.count D.ang D.acute hz]
  refine power_eigen ?_ m
  rw [barePair,← mulVec_mulVec,power_eigen ((S.line i).entire_action l z),mulVec_smul,
    (S.line i).shift_eigen,smul_smul,mul_comm]

include D in
theorem expansion (m : ℕ) (hz : z.re = 1/2) :
    rectangleTrace C P n m z = ∑ i, ‖(S.line i).bare P z‖^(2*m) := by
  rw [rectangleTrace,S.raw_trace D m hz,Complex.norm_of_nonneg
    (sum_nonneg fun i _ => by positivity),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [RowLine.bare,norm_mul,mul_pow,Complex.norm_exp,← exp_nat_mul]
  simp only [Complex.mul_re,Complex.neg_re,Complex.natCast_re,Complex.neg_im,
    Complex.natCast_im,neg_zero,zero_mul,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

end RowSpectrum

end Quench.Potts
end
