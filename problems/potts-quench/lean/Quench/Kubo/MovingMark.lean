module

public import Quench.Kubo.ComplexHeat

/-!
# The detector at any real time obeys the same partition estimate
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

open NormedSpace

variable {A R : ℝ}

def moved (t : ℝ) (D : Matrix X X ℂ) := unitary C n (-t) * D * unitary C n t

omit [Nonempty C] in
theorem motion_cancel (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (t : ℝ) :
    unitary C n t * unitary C n (-t) = 1 := by
  simpa only [neg_neg] using motion_unit C n (-t)

theorem moved_base (t β : ℝ) : moved t (exponent C n β) = exponent C n β := by
  rw [moved,(motion_commute _ _ _ _).eq,Matrix.mul_assoc,motion_unit,mul_one]

omit [Nonempty C] in
theorem moved_hermitian (t : ℝ) {D : Matrix X X ℂ} (hd : D.IsHermitian) :
    (moved t D).IsHermitian := by
  rw [IsHermitian,moved,conjTranspose_mul,conjTranspose_mul,hd.eq,
    motion_adjoint,motion_adjoint,neg_neg,← Matrix.mul_assoc]

omit [Nonempty C] in
theorem moved_exp (t : ℝ) (D : Matrix X X ℂ) : exp (moved t D) = moved t (exp D) := by
  rw [moved,moved,motion_inverse]
  exact Matrix.exp_conj' _ _ (Matrix.isUnit_exp _)

omit [Nonempty C] in
theorem moved_trace (t : ℝ) (D : Matrix X X ℂ) : trace (moved t D) = trace D := by
  rw [moved,trace_mul_cycle,motion_cancel,one_mul]

omit [Nonempty C] in
theorem moved_smul (t a : ℝ) (D : Matrix X X ℂ) : moved t (a • D) = a • moved t D := by
  rw [moved,moved,Matrix.mul_smul,Matrix.smul_mul]

theorem BoundedTilt.evolve {D : Matrix X X ℂ} (h : BoundedTilt A (exponent C n β) D R) (t : ℝ) :
    BoundedTilt A (exponent C n β) (moved t D) R := by
  refine ⟨moved_hermitian t h.1,fun y hy => ?_⟩
  have he : exponent C n β + y • moved t D = moved t (exponent C n β + y • D) := by
    rw [← moved_smul,show moved t (exponent C n β + y • D) =
      moved t (exponent C n β) + moved t (y • D) by rw [moved,moved,moved,Matrix.mul_add,Matrix.add_mul],
      moved_base]
  rw [he]
  exact ⟨moved_hermitian t (h.2 y hy).1,by rw [moved_exp,moved_trace]; exact (h.2 y hy).2⟩

variable [NeZero n]

omit [Nonempty C] in
theorem mark_reading (f : C → ℝ) (M : Matrix X X ℝ) (a t : ℝ) :
    (trace (moved t (a • embed X (Twist.site 0 f)) * embed X M)).re = a * observe f t M := by
  rw [moved_smul,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    observe_apply,trace_mul_cycle ((Twist.site 0 f).map Complex.ofReal * unitary C n t),
    moved,embed_apply,embed_apply,Matrix.mul_assoc (unitary C n (-t))]

omit [NeZero n] in
theorem prepared_line (B : Matrix X X ℝ) (β s z : ℝ) :
    exponent C n β + (z:ℂ) • embed X (β • (s • B)) =
      embed X (β • ((n * bulkEnergy C) • (1 : Matrix X X ℝ) - H (finRotate n) + (s*z) • B)) := by
  have he (D : Matrix X X ℂ) : (z:ℂ) • D = z • D :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) z D).symm
  rw [he,exponent,← map_smul,← map_add,
    smul_add,smul_comm z β,smul_smul z,mul_comm z]

theorem physical_reading (f : C → ℝ) (B : Matrix X X ℝ) (β t a s z : ℝ) :
    (tiltedReading (exponent C n β) (embed X (β • (s • B)))
      (moved t (a • embed X (Twist.site 0 f))) z).re =
      a * released β t f n ((s*z) • B) := by
  rw [tiltedReading,traceMark,traceMoment,prepared_line,← embed_exp,embed_trace,
    Complex.div_ofReal_re,mark_reading,released_eq,prepared,mul_div_assoc]

end Quench.Potts.Kubo
end
