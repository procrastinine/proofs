import Kpz.ThermalCurrent.VertexBound

/-!
# Interpolation of a skew-adjoint unitary scattering gate

An angle from zero to π/2 interpolates directly between the identity
and the gate. Its derivative is multiplication by the original gate.
All the estimates below use operator norm.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator
namespace Kpz.ThermalCurrent.Turn

variable {τ : Type} [Fintype τ] [DecidableEq τ]
    {R X Y : Matrix τ τ ℂ}

def gate (R : Matrix τ τ ℂ) (t : ℝ) := Real.cos t • (1 : Matrix τ τ ℂ) + Real.sin t • R

def Valid (R : Matrix τ τ ℂ) := Rᴴ = -R ∧ Rᴴ * R = 1

omit [Fintype τ] in
theorem at_zero (R : Matrix τ τ ℂ) : gate R 0 = 1 := by simp [gate]

omit [Fintype τ] in
theorem at_half (R : Matrix τ τ ℂ) : gate R (Real.pi/2) = R := by simp [gate]

theorem Valid.square (h : Valid R) : R*R = -1 := by
  have e := h.2
  rw [h.1,neg_mul] at e
  exact neg_eq_iff_eq_neg.mp e

theorem Valid.unitary (h : Valid R) (t : ℝ) : (gate R t)ᴴ * gate R t = 1 := by
  rw [gate,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,conjTranspose_one,
    star_trivial,star_trivial,h.1, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [smul_mul_smul_comm,neg_mul,Matrix.one_mul,Matrix.mul_one,h.square,neg_neg,
    smul_neg, mul_comm (Real.sin t) (Real.cos t)]
  have he := Real.sin_sq_add_cos_sq t
  rw [sq,sq,add_comm] at he
  rw [← add_assoc, add_neg_cancel_right,← add_smul,he,one_smul]

theorem Valid.derivative (h : Valid R) (t : ℝ) :
    HasDerivAt (gate R) (gate R t * R) t := by
  refine (((Real.hasDerivAt_cos t).smul_const (1 : Matrix τ τ ℂ)).add
    ((Real.hasDerivAt_sin t).smul_const R)).congr_deriv ?_
  rw [gate,Matrix.add_mul,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,h.square,
    smul_neg,neg_smul,add_comm]

theorem Valid.derivative_star (h : Valid R) (t : ℝ) :
    HasDerivAt (fun u => (gate R u)ᴴ) (-(R*(gate R t)ᴴ)) t := by
  refine (h.derivative t).star.congr_deriv ?_
  change (gate R t * R)ᴴ = _
  rw [conjTranspose_mul,h.1,Matrix.neg_mul]

theorem Valid.derivative_left (h : Valid R) {f : ℝ → Matrix τ τ ℂ} {F : Matrix τ τ ℂ}
    {t : ℝ} (hf : HasDerivAt f F t) :
    HasDerivAt (fun u => (gate R u)ᴴ * f u)
      (-(R*(gate R t)ᴴ)*f t + (gate R t)ᴴ * F) t :=
  (h.derivative_star t).mul hf

theorem Valid.conjugate_derivative (h : Valid R) {f : ℝ → Matrix τ τ ℂ} {F : Matrix τ τ ℂ}
    {t : ℝ} (hf : HasDerivAt f F t) :
    HasDerivAt (fun u => (gate R u)ᴴ * f u * gate R u)
      (adM ((gate R t)ᴴ * f t * gate R t) R + (gate R t)ᴴ * F * gate R t) t := by
  refine ((h.derivative_left hf).mul (h.derivative t)).congr_deriv ?_
  simp only [ad_apply,Matrix.neg_mul,Matrix.add_mul,
    Matrix.mul_assoc]
  abel

theorem ad_gate (X R : Matrix τ τ ℂ) (t : ℝ) :
    adM X (gate R t) = Real.sin t • adM X R := by
  simp only [gate,ad_apply, Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_one,Matrix.one_mul,add_sub_add_left_eq_sub,smul_sub]

theorem ad_bound (X Y : Matrix τ τ ℂ) : ‖adM X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  rw [ad_apply]
  exact (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans_eq (by ring))

theorem gate_comm (X R : Matrix τ τ ℂ) (t : ℝ) :
    ‖adM X (gate R t)‖ ≤ ‖adM X R‖ := by
  rw [ad_gate,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one t)

variable [Nonempty τ]

theorem sandwich_norm {U : Matrix τ τ ℂ} (hu : Uᴴ * U = 1) (X : Matrix τ τ ℂ) :
    ‖Uᴴ * X * U‖ ≤ ‖X‖ := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_unitary hu,mul_one]
  exact (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose,norm_unitary hu,one_mul])

theorem sandwich_ad {U : Matrix τ τ ℂ} (hu : Uᴴ * U = 1) (X : Matrix τ τ ℂ) :
    ‖Uᴴ * X * U - X‖ ≤ ‖adM X U‖ := by
  have he : Uᴴ * X * U - X = Uᴴ * adM X U := by
    rw [ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans_eq (by rw [l2_opNorm_conjTranspose,norm_unitary hu,one_mul])

end Kpz.ThermalCurrent.Turn
