import Kpz.Profile.ScatterLift
import Kpz.Profile.ScatterSquare

/-!
# Matrices preserving a plane

To transport the highest vector equations we need to test all matrices
preserving a chosen plane. Removing the block that maps this plane into
its orthogonal complement gives a continuous family of such tests.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.Profile.Scatter

def firstBlock (d a : ℕ) : Plane (Fin d) :=
  ⟨Matrix.diagonal (fun i : Fin d => if i.val < a then (1 : ℂ) else 0), by
    constructor
    · apply Matrix.ext
      intro i j
      rw [diagonal_mul, diagonal_apply]
      split_ifs <;> simp_all
    · change _ᴴ = _
      ext i j
      by_cases h : i = j
      · subst j
        simp
      simp [h, Ne.symm h]⟩

variable {d a s : ℕ}

lemma trace_firstBlock (ha : a ≤ d) : trace (firstBlock d a).val = (a : ℂ) := by
  simp only [firstBlock, trace_diagonal, Finset.sum_boole, occupied_count ha]

lemma firstBlock_moment (s : ℕ) (i j : Fin d) :
    (s : ℂ) * (firstBlock d a).val i j = if i = j then (level a s i : ℂ) else 0 := by
  by_cases h : i = j
  · subst j
    by_cases g : i.val < a <;> simp [firstBlock, level, g]
  simp [firstBlock, h]

def preserving {κ : Type} [Fintype κ] [DecidableEq κ] (P : Plane κ)
    (M : Matrix κ κ ℂ) := M - (1 - P.val) * M * P.val

lemma preserving_entry (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    preserving (firstBlock d a) M i j =
      if i.val < a ∨ a ≤ j.val then M i j else 0 := by
  rw [preserving, firstBlock]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    mul_diagonal, diagonal_mul]
  by_cases g : i.val < a <;> by_cases h : j.val < a <;> simp [g, h]

lemma preserving_single (i j : Fin d) (c : ℂ) :
    preserving (firstBlock d a) (Matrix.single i j c) =
      if i.val < a ∨ a ≤ j.val then Matrix.single i j c else 0 := by
  ext k l
  rw [preserving_entry]
  split_ifs with h g <;> simp only [Matrix.single_apply, Matrix.zero_apply] <;>
    split_ifs with hb <;> simp_all
  omega

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma rotate_mul (u : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    rotate u.val (A * B) = rotate u.val A * rotate u.val B := by
  have h : u.valᴴ * u.val = 1 := UnitaryGroup.star_mul_self u
  unfold rotate
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ u.valᴴ u.val, h, Matrix.mul_one]

lemma rotate_preserving [Nonempty κ] (u : unitaryGroup κ ℂ) (P : Plane κ) (M : Matrix κ κ ℂ) :
    rotate u.val (preserving P M) = preserving (rotatePlane u P) (rotate u.val M) := by
  have h : u.val * u.valᴴ = 1 := mul_eq_one_comm.mp (UnitaryGroup.star_mul_self u)
  have sub (A B : Matrix κ κ ℂ) :
      rotate u.val (A - B) = rotate u.val A - rotate u.val B := by
    rw [rotate, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  unfold preserving
  rw [sub, rotate_mul, rotate_mul, sub]
  simp only [rotatePlane, rotate, Matrix.mul_one, h]

lemma rotate_pair_trace [Nonempty κ] (u : unitaryGroup κ ℂ) (A B : Matrix κ κ ℂ) :
    trace (rotate u.val A * rotate u.val B) = trace (A * B) := by
  rw [← rotate_mul, rotate_trace (UnitaryGroup.star_mul_self u)]

end Kpz.Profile.Scatter
