import Kpz.ThermalTransport.Pinching
import Kpz.ThermalTransport.Fresh

/-!
# The joint square in a prescribed interval state

We view a squared register error as a real linear functional of the
physical density. This functional is positive. Right multiplication by
the square root of the physical density reduces it to an ordinary
tracial Hilbert–Schmidt norm, so the same register projection minimizes
the error for every physical density.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n : ℕ} [NeZero d]
    (M N : Joint α d n) (P : Obs d n)

def average (M : Joint α d n) : Obs d n →ₗ[ℝ] ℝ where
  toFun P := (ntr (P * ptrA M)).re
  map_add' A B := by rw [add_mul,ntr_add,Complex.add_re]
  map_smul' t A := by
    rw [← Complex.coe_smul,Matrix.smul_mul,ntr_smul,Complex.re_ofReal_mul,
      RingHom.id_apply,smul_eq_mul]

omit [NeZero d] [DecidableEq α] in
theorem average_apply : average M P = (ntr (P * ptrA M)).re := rfl

omit [NeZero d] in
theorem average_smul (t : ℝ) : average (t • M) P = t * average M P := by
  rw [average_apply,average_apply,← Complex.coe_smul,← ptrAL_apply,map_smul,
    ptrAL_apply,Matrix.mul_smul,ntr_smul,Complex.re_ofReal_mul]

omit [DecidableEq α] in
theorem average_mono (hp : 0 ≤ P) (h : M ≤ N) : average M P ≤ average N P := by
  have he := Block.nonneg_ntr_product hp (sub_nonneg.mpr (ptr_mono h))
  rw [Matrix.mul_sub,ntr_sub] at he
  exact (Complex.le_def.mp (sub_nonneg.mp he)).1

/-- Squared norm with the register in the tracial state. -/
def square (M : Joint α d n) := average (Mᴴ*M)

omit [DecidableEq α] in
theorem square_nonneg (hp : 0 ≤ P) : 0 ≤ square M P :=
  (Complex.nonneg_iff.mp (Block.nonneg_ntr_product hp (ptr_positive
    (show 0 ≤ Mᴴ * M from star_mul_self_nonneg _)))).1

omit [NeZero d] in
theorem residual_right (A : Obs d n) :
    residual (M * siteHom α _ A) = residual M * siteHom α _ A := by
  rw [residual_eq,residual_eq,Kpz.Rows.Finite.ptrA_mul_siteHom,map_mul,Matrix.sub_mul]

omit [NeZero d] in
theorem square_weighted {A : Obs d n} (ha : A * Aᴴ = P) :
    square M P = ((Fintype.card (Cfg d n):ℝ)⁻¹ * (Fintype.card α:ℝ)⁻¹) *
      hn (M * siteHom α _ A)^2 := by
  rw [square,average_apply,ntr,Kpz.Rows.Finite.trace_mul_ptrA,hn_sq,Matrix.conjTranspose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc Mᴴ,← Matrix.mul_assoc (siteHom α _ A)ᴴ,Matrix.trace_mul_cycle,
    conjTranspose_siteHom,← map_mul,ha,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,mul_assoc]

variable [Nonempty α]

omit [NeZero d] in
theorem square_residual (hp : 0 ≤ P) : square (residual M) P ≤ square M P := by
  have h : CFC.sqrt P * (CFC.sqrt P)ᴴ = P := by
    rw [show (CFC.sqrt P)ᴴ = CFC.sqrt P from IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)]
    exact CFC.sqrt_mul_sqrt_self P
  rw [square_weighted _ P h,square_weighted M P h,← residual_right]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [residual_eq]
  exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) (hn_sq_pyth _).symm

omit [NeZero d] in
theorem average_one (hn : ntr P = 1) : average (1 : Joint α d n) P = 1 := by
  rw [average_apply,Gate.ptrA_one',Matrix.mul_one,hn,Complex.one_re]

theorem square_le (hp : 0 ≤ P) (hn : ntr P = 1) : square M P ≤ ‖M‖^2 := by
  refine (average_mono (Mᴴ*M) _ P hp (upper_sq le_rfl)).trans_eq ?_
  rw [average_smul,average_one P hn,mul_one]

end Kpz.ThermalTransport.Auxiliary
