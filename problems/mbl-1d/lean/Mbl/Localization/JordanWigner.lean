module

public import Mbl.Localization.Parity
public import Mbl.Localization.CAR

/-!
# Jordan–Wigner transformation in the configuration basis

A matrix entry of the spin lowering operator changes just one bit. With
the sign from the spins on its left, it gives a concrete representation
of the canonical anticommutation relations on the full spin chain. The
signed occupations are exactly the physical Pauli Z matrices.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {i j : I}

/-- Matrix on the Hilbert space of the spin chain. -/
abbrev Operator (I : Type*) := Matrix (Bits I) (Bits I) ℂ

/-- Signed lowering or raising operator according to its output spin. -/
def ladder (p : I → ℤ) (i : I) (b : Bool) : Operator I :=
  Matrix.of fun x y => if flip i x = y then if x i = b then parity p i x else 0 else 0

theorem ladder_mul (p : I → ℤ) (i : I) (b : Bool) (A : Operator I) (x y : Bits I) :
    (ladder p i b * A) x y = if x i = b then parity p i x * A (flip i x) y else 0 := by
  simp [Matrix.mul_apply, ladder, ite_mul]

theorem ladder_pair (p : I → ℤ) (i j : I) (b d : Bool) (x y : Bits I) :
    (ladder p i b * ladder p j d) x y =
    if x i = b ∧ flip i x j = d ∧ flip j (flip i x) = y then
      parity p i x * parity p j (flip i x) else 0 := by
  rw [ladder_mul]
  simp only [ladder, Matrix.of_apply]
  split_ifs <;> simp_all

theorem star_ladder (p : I → ℤ) (i : I) (b : Bool) :
    star (ladder p i b) = ladder p i (!b) := by
  ext x y
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  by_cases h : flip i x = y
  · subst y
    cases hx : x i <;> cases b <;> simp [ladder, hx, parity_star]
  · have h' : flip i y ≠ x := fun he => h ((flip_eq_iff i y x).mp he).symm
    simp [ladder, h, h']

theorem ladder_square_zero (p : I → ℤ) (i : I) (b : Bool) :
    ladder p i b * ladder p i b = 0 := by
  ext x y
  cases hx : x i <;> cases b <;> simp [ladder_pair, hx]

theorem ladder_diagonal (p : I → ℤ) (i : I) (b : Bool) :
    ladder p i b * ladder p i (!b) =
      diagonal (fun x : Bits I => if x i = b then (1 : ℂ) else 0) := by
  ext x y
  rw [ladder_pair, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    cases hx : x i <;> cases b <;> simp [hx, parity_sq]
  · simp [h]

/-- The parity flips in exactly one of the two possible orders. -/
theorem ladder_anti (hp : Function.Injective p) (h : i ≠ j) (b d : Bool) :
    ladder p i b * ladder p j d + ladder p j d * ladder p i b = 0 := by
  ext x y
  rw [Matrix.add_apply, ladder_pair, ladder_pair, flip_other h, flip_other h.symm,
    flip_comm i j, Matrix.zero_apply]
  rcases lt_or_gt_of_ne (hp.ne h) with hl | hl
  · rw [parity_flip_of_lt hl, parity_flip_of_le hl.le]
    split_ifs <;> simp_all
    ring
  · rw [parity_flip_of_lt hl, parity_flip_of_le hl.le]
    split_ifs <;> simp_all
    ring

theorem ladder_mixed_self (p : I → ℤ) (i : I) :
    ladder p i false * ladder p i true + ladder p i true * ladder p i false = 1 := by
  change ladder p i false * ladder p i (!false) + ladder p i true * ladder p i (!true) = 1
  rw [ladder_diagonal p i false, ladder_diagonal p i true, Matrix.diagonal_add]
  ext x y
  cases hx : x i <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hx]

/-- The Jordan–Wigner family on an arbitrary finite set of integer sites. -/
def fermions (hp : Function.Injective p) : CAR I (Operator I) where
  c i := ladder p i false
  anti i j := by
    by_cases h : i = j
    · simp [h, ladder_square_zero]
    · exact ladder_anti hp h _ _
  mixed i j := by
    rw [star_ladder]
    by_cases h : i = j
    · simp [h, ladder_mixed_self]
    · simpa [h] using ladder_anti hp h false true

/-- Signed occupations coincide with the original longitudinal spins. -/
theorem fermion_charge (hp : Function.Injective p) (i : I) :
    charge ((fermions hp).c i) = siteZ i := by
  have ho : occupation ((fermions hp).c i) =
      diagonal (fun x : Bits I => if x i = true then (1 : ℂ) else 0) := by
    simp only [occupation, fermions, star_ladder]
    exact ladder_diagonal p i true
  rw [charge, ho]
  ext x y
  by_cases h : x = y
  · subst y
    cases hx : x i <;> norm_num [siteZ, realDiag, spin, hx]
  · simp [siteZ, realDiag, h]

end Spin

end Mbl.Localization
