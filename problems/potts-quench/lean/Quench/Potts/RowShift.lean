module

public import Quench.Potts.RowLine
public import Quench.Potts.Rectangles.ProjectedTrace
public import Mathlib.GroupTheory.OrderOfElement

/-!
# The translation on every common eigenline

The homogeneous row with vanishing first coordinate acts by physical
translation. Evaluating the eigenvector equation along an orbit gives
the exact finite-volume momentum quantization.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J}

theorem homogeneous_shift (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) :
    homogeneous C s (0 : ℂ) 1 = (Fintype.card C : ℂ)^Fintype.card J •
      (shift (C := C) s.symm).map Complex.ofReal := by
  ext b a
  have he : (fun i => a (s i)) = b ↔ b ∘ s.symm = a := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro h
      subst a
      funext i
      simp
  simp only [homogeneous, Matrix.of_apply, zero_mul, zero_add, one_mul, mul_one,
    prod_mul_distrib, prod_const, card_univ, prod_eq_indicator (fun i => a (s i)) b,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, shift, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, he]

theorem shift_inverse_complex (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) :
    (shift (C := C) s).map Complex.ofReal * (shift s.symm).map Complex.ofReal = 1 := by
  change (shift (C := C) s).map Complex.ofRealHom * (shift s.symm).map Complex.ofRealHom = _
  rw [← Matrix.map_mul, shift_inverse]
  ext a b
  simp [Matrix.one_apply]

theorem shift_apply (s : Equiv.Perm J) (v : (J → C) → ℂ) (b : J → C) :
    ((shift s).map Complex.ofReal *ᵥ v) b = v (b ∘ s) := by
  simp [Matrix.mulVec, dotProduct, shift, apply_ite Complex.ofReal, ite_mul]

namespace RowLine

variable (L : RowLine C s) [Nonempty C]

/-- The physical forward translation, written as the inverse of the
matrix called shift in the transfer formulas. -/
theorem physical_shift_eigen :
    (shift s.symm).map Complex.ofReal *ᵥ L.v =
      L.value ((shift s.symm).map Complex.ofReal) • L.v := by
  have h := L.homogeneous_eigen 0 1
  rw [homogeneous_shift, Matrix.smul_mulVec, L.value_smul, mul_smul] at h
  have hq : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact smul_right_injective _ (pow_ne_zero (Fintype.card J) hq) h

theorem shift_inverse_value :
    L.value ((shift s).map Complex.ofReal) * L.value ((shift s.symm).map Complex.ofReal) = 1 := by
  rw [← L.value_mul _ L.physical_shift_eigen, shift_inverse_complex, L.value_one]

theorem shift_eigen :
    (shift s).map Complex.ofReal *ᵥ L.v = L.value ((shift s).map Complex.ofReal) • L.v := by
  have h : L.value ((shift s.symm).map Complex.ofReal) ≠ 0 :=
    right_ne_zero_of_mul_eq_one L.shift_inverse_value
  refine smul_right_injective _ h ?_
  dsimp only
  rw [← Matrix.mulVec_smul, ← L.physical_shift_eigen, Matrix.mulVec_mulVec,
    shift_inverse_complex, Matrix.one_mulVec, smul_smul, mul_comm, L.shift_inverse_value, one_smul]

omit [Nonempty C] in
theorem perm_pow {p : Equiv.Perm J} {w : ℂ}
    (he : (shift p).map Complex.ofReal *ᵥ L.v = w • L.v) (m : ℕ) (b : J → C) :
    L.v (b ∘ ⇑(p^m : Equiv.Perm J)) = w^m * L.v b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    have h := congrFun he b
    rw [shift_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [pow_succ' p, show b ∘ ⇑(p*p^m) = (b ∘ p) ∘ ⇑(p^m) from rfl, ih, h, pow_succ, mul_assoc]

omit [Nonempty C] in
theorem perm_period {p : Equiv.Perm J} {w : ℂ}
    (he : (shift p).map Complex.ofReal *ᵥ L.v = w • L.v) {m : ℕ} (hm : p^m = 1) :
    w^m = 1 := by
  have h := L.perm_pow he m L.pivot
  rw [hm] at h
  exact (mul_right_cancel₀ L.pivot_ne (h.symm.trans (one_mul _).symm))

theorem shift_norm : ‖L.value ((shift s).map Complex.ofReal)‖ = 1 := by
  have h := L.perm_period L.shift_eigen (pow_orderOf_eq_one s)
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one (orderOf_pos s).ne').mp ?_
  rw [← norm_pow, h, norm_one, one_pow]

theorem physical_shift_norm : ‖L.value ((shift s.symm).map Complex.ofReal)‖ = 1 := by
  have h := congrArg norm L.shift_inverse_value
  simpa only [norm_mul, L.shift_norm, one_mul, norm_one] using h

end RowLine

end Quench.Potts
end
