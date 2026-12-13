module

public import Quench.Potts.RowGenerator
public import Quench.Potts.RowShift
public import Quench.Potts.Vacuum
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Adjoints and the real energy of a physical row eigenvector

The same finite line diagonalizes the adjoints. The proof uses the
translated complementary homogeneous row, so no division by a spectral
weight is needed at an endpoint.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

open scoped ComplexOrder

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J}

theorem complex_shift_mul (s : Equiv.Perm J)
    (M : Matrix (J → C) (J → C) ℂ) (b a : J → C) :
    ((shift (C := C) s).map Complex.ofReal * M) b a = M (b ∘ s) a := by
  simp [Matrix.mul_apply, shift, apply_ite Complex.ofReal, ite_mul]

omit [DecidableEq J] in
theorem homogeneous_conj (C : Type*) [Fintype C] [DecidableEq C]
    (s : Equiv.Perm J) (a d : ℂ) :
    (homogeneous C s a d)ᴴ = (homogeneous C s (star a) (star d))ᵀ := by
  ext b c
  simp [homogeneous, apply_ite (starRingEnd ℂ)]

omit [DecidableEq J] in
theorem transfer_conj (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (r : ℂ) :
    (transfer C s r)ᴴ = (transfer C s (star r))ᵀ := by
  rw [← homogeneous_one, homogeneous_conj, star_one, homogeneous_one]

theorem homogeneous_transposed (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J)
    {D : ℂ} (h : D^2 = (Fintype.card C : ℂ)) (hD : D ≠ 0) (a d : ℂ) :
    (homogeneous C s a d)ᵀ = (shift s).map Complex.ofReal *
      homogeneous C s (D*d) (a/D) := by
  ext b c
  rw [complex_shift_mul, homogeneous_transpose C s D a d h hD]

theorem H_conjTranspose (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) :
    ((H (C := C) s).map Complex.ofReal)ᴴ = (H s).map Complex.ofReal := by
  have ht := G_transpose (C := C) s
  rw [G, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at ht
  have he := sub_right_inj.mp ht
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun he a) b)

namespace RowLine

variable (L : RowLine C s) {M : Matrix (J → C) (J → C) ℂ} {z w : ℂ}

theorem adjoint_value (h : M *ᵥ L.v = z • L.v)
    (h' : Mᴴ *ᵥ L.v = w • L.v) : w = star z := by
  have hn : star L.v ⬝ᵥ L.v ≠ 0 := fun he => L.ne (dotProduct_star_self_eq_zero.mp he)
  have he := Matrix.dotProduct_mulVec (star L.v) Mᴴ L.v
  rw [h', ← Matrix.star_mulVec, h, star_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul] at he
  exact mul_right_cancel₀ hn he

def energy : ℝ := (L.value ((H s).map Complex.ofReal)).re

theorem energy_ofReal :
    (L.energy : ℂ) = L.value ((H s).map Complex.ofReal) := by
  apply Complex.conj_eq_iff_re.mp
  exact (L.adjoint_value L.H_eigen (by rw [H_conjTranspose]; exact L.H_eigen)).symm

theorem H_action : (H s).map Complex.ofReal *ᵥ L.v = (L.energy : ℂ) • L.v := by
  rw [L.energy_ofReal, L.H_eigen]

variable [Nonempty C]

theorem homogeneous_transpose_eigen {D : ℂ}
    (h : D^2 = (Fintype.card C : ℂ)) (hD : D ≠ 0) (a d : ℂ) :
    (homogeneous C s a d)ᵀ *ᵥ L.v =
      (L.value ((shift s).map Complex.ofReal) * L.value (homogeneous C s (D*d) (a/D))) • L.v := by
  rw [homogeneous_transposed C s h hD, ← Matrix.mulVec_mulVec, L.homogeneous_eigen,
    Matrix.mulVec_smul, L.shift_eigen, smul_smul, mul_comm]

theorem homogeneous_reflection {D : ℂ}
    (h : D^2 = (Fintype.card C : ℂ)) (hD : D ≠ 0) (a d : ℂ) :
    L.value (homogeneous C s (D * star d) (star a/D)) =
      L.value ((shift s.symm).map Complex.ofReal) * star (L.value (homogeneous C s a d)) := by
  have he := L.adjoint_value (L.homogeneous_eigen a d)
    (by rw [homogeneous_conj]; exact L.homogeneous_transpose_eigen h hD _ _)
  rw [← he, ← mul_assoc, mul_comm (L.value ((shift s.symm).map Complex.ofReal)),
    L.shift_inverse_value, one_mul]

theorem homogeneous_adjoint (a d : ℂ) :
    (homogeneous C s a d)ᴴ *ᵥ L.v = star (L.value (homogeneous C s a d)) • L.v := by
  let D : ℂ := (Real.sqrt (Fintype.card C) : ℝ)
  have hD : D ≠ 0 := by unfold D; positivity
  have h : D^2 = (Fintype.card C : ℂ) := by
    unfold D
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [homogeneous_conj, L.homogeneous_transpose_eigen h hD,
    L.homogeneous_reflection h hD, ← mul_assoc, L.shift_inverse_value, one_mul]

theorem transfer_adjoint (r : ℂ) :
    (transfer C s r)ᴴ *ᵥ L.v = star (L.value (transfer C s r)) • L.v := by
  simpa only [homogeneous_one] using L.homogeneous_adjoint 1 r

theorem transfer_transpose (r : ℂ) :
    (transfer C s (star r))ᵀ *ᵥ L.v = star (L.value (transfer C s r)) • L.v := by
  rw [← transfer_conj, L.transfer_adjoint]

end RowLine

end Quench.Potts
end
