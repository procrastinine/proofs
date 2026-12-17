import Kpz.ThermalTransport.LargeBlock
import Kpz.ThermalTransport.StackEstimate
import Kpz.ThermalCurrent.VertexBlocks

/-!
# Conditional second moments in a finite Gibbs interval

Squares can be compared across a renewal event without conditioning
the matrix norm itself. This allows a different observable for each
short mark in a single Cauchy–Schwarz estimate.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n : ℕ} [NeZero d]

omit [NeZero d] in
theorem segment_state (P : Segment d) (h : P.len = n) :
    0 ≤ P.atLength n ∧ ntr (P.atLength n) = 1 := by
  subst n
  simpa [Segment.atLength] using And.intro P.nonneg P.normalized

theorem sweep_op {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (R : Gate α d) (X : Obs d n) : ‖R.TcU X‖ ≤ ‖X‖ :=
  (norm_ptrA _).trans ((sweep_norm R.Ug_unitary.1 _).trans (norm_siteHom _ _))

def moment (X : Obs d n) : Obs d n →ₗ[ℝ] ℝ where
  toFun P := (ntr (P * (Xᴴ * X))).re
  map_add' _ _ := by rw [Matrix.add_mul,ntr_add,Complex.add_re]
  map_smul' t A := by
    rw [← Complex.coe_smul,Matrix.smul_mul,ntr_smul,Complex.re_ofReal_mul,
      RingHom.id_apply,smul_eq_mul]

omit [NeZero d] in
theorem moment_eq (P X : Obs d n) : moment X P = (ntr (P * (Xᴴ*X))).re := rfl

theorem moment_nonneg (X : Obs d n) {P : Obs d n} (hp : 0 ≤ P) : 0 ≤ moment X P :=
  (Complex.nonneg_iff.mp (nonneg_ntr_product hp (show 0 ≤ Xᴴ * X from star_mul_self_nonneg _))).1

theorem moment_le (X : Obs d n) {P : Obs d n} (hp : 0 ≤ P) (hn : ntr P = 1) :
    moment X P ≤ ‖X‖^2 :=
  (Complex.re_le_norm _).trans ((state_estimate hp hn _).trans_eq
    (by rw [Matrix.l2_opNorm_conjTranspose_mul_self,sq]))

theorem moment_free (η : Bond d) (β : ℝ) (X : Obs d n) :
    moment X (freeState η β n) = (freeNorm η β X)^2 := by
  rw [moment_eq,freeState_eval,freeNorm,sq_sqrt (gibbs_nonneg _ _ _ (η.HZ_conjTranspose _ _))]

theorem state_cauchy (X Y : Obs d n) {P : Obs d n} (hp : 0 ≤ P) :
    ‖ntr (P * (Xᴴ * Y))‖^2 ≤ moment X P * moment Y P := by
  let A := CFC.sqrt P
  have ha : A * Aᴴ = P := by
    rw [show Aᴴ = A from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)]
    exact CFC.sqrt_mul_sqrt_self P
  have h (X Y : Obs d n) : trace (P * (Xᴴ * Y)) =
      ⟪hsEquiv (X * A), hsEquiv (Y * A)⟫_ℂ := by
    rw [inner_hsEquiv,Matrix.conjTranspose_mul,← Matrix.mul_assoc _ Y A,Matrix.trace_mul_cycle _ _ A]
    simp only [← Matrix.mul_assoc,ha]
  have h₁ (X : Obs d n) :
      moment X P = (Fintype.card (Cfg d n):ℝ)⁻¹ * ‖hsEquiv (X*A)‖^2 := by
    rw [moment_eq,ntr,h,inner_self_eq_norm_sq_to_K,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,Complex.re_ofReal_mul,RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow,Complex.ofReal_re]
  rw [ntr,h,h₁,h₁,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,
    mul_mul_mul_comm (a := (Fintype.card (Cfg d n):ℝ)⁻¹),← sq,← mul_pow ‖hsEquiv (X*A)‖ ‖hsEquiv (Y*A)‖]
  gcongr
  exact norm_inner_le_norm _ _

end Kpz.ThermalTransport
