module

public import Quench.Potts.RowRotation
public import Quench.Potts.Twist.Marks

/-!
# Oblique rotation of two spin marks

On the even sublattice of the torus the separation is given by a
number of pairs of time steps and a number of spatial shifts. Exchanging
the periods interchanges these two coordinates. The relative bulk factor
in the vacuum normalization cancels when dividing by the partition sum.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n m : ℕ} [NeZero n] [NeZero m]

def twoMarks {K : Type*} [CommSemiring K] (M : Matrix (Fin n → C) (Fin n → C) K)
    (f g : C → K)
    (i : Fin m) (j : Fin n) :=
  trace (Twist.site (n := n) 0 f * M^i.val * Twist.site j g * M^(m-i.val))

omit [NeZero m] in
theorem twoMarks_smul {K : Type*} [CommSemiring K] (c : K)
    (M : Matrix (Fin n → C) (Fin n → C) K) (f g : C → K) (i : Fin m) (j : Fin n) :
    twoMarks (c • M) f g i j = c ^ m * twoMarks M f g i j := by
  simp only [twoMarks, smul_pow, Matrix.mul_smul, Matrix.smul_mul, trace_smul,
    smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel i.isLt.le]

theorem barePair_rotate_two (l : ℝ) (z : ℂ) (f g : C → ℂ) (i : Fin m) (j : Fin n) :
    twoMarks (barePair C n l z) f g i j = twoMarks (barePair C m l z) f g j i := by
  have he := Twist.exchange_two (Commute.refl (1 : Equiv.Perm C))
    (amplitude l (1-z)) (amplitude l z / (2 * (Real.cos l : ℂ))) f g i j
  rw [twoMarks, twoMarks, barePair_eq, barePair_eq]
  simpa only [Twist.closure_site, Twist.ring_one] using he

variable [Nonempty C] (Ω : Vacuum (finRotate n) C) (Ψ : Vacuum (finRotate m) C)

omit [NeZero m] in
theorem pairMatrix_two (l : ℝ) (z : ℂ) (f g : C → ℂ) (i : Fin m) (j : Fin n) :
    twoMarks (pairMatrix Ω l z) f g i j =
      (Ω.line.entireValue l z)⁻¹ ^ (2*m) * twoMarks (barePair C n l z) f g i j := by
  rw [pairMatrix_eq, twoMarks_smul, pow_mul]

theorem pairMatrix_rotate_two (l : ℝ) (z : ℂ)
    (hΨ : Ψ.line.entireValue l z ≠ 0) (f g : C → ℂ) (i : Fin m) (j : Fin n) :
    twoMarks (pairMatrix Ω l z) f g i j =
      (Ψ.line.entireValue l z) ^ (2*n) / (Ω.line.entireValue l z) ^ (2*m) *
        twoMarks (pairMatrix Ψ l z) f g j i := by
  rw [pairMatrix_two, pairMatrix_two, barePair_rotate_two,
    div_eq_inv_mul, ← inv_pow, mul_assoc _ (Ψ.line.entireValue l z ^ (2*n)),
    ← mul_assoc (Ψ.line.entireValue l z ^ (2*n)), inv_pow (Ψ.line.entireValue l z),
    mul_inv_cancel₀ (pow_ne_zero _ hΨ), one_mul]

theorem pairMatrix_correlation_rotate (l : ℝ) (z : ℂ)
    (hΩ : Ω.line.entireValue l z ≠ 0) (hΨ : Ψ.line.entireValue l z ≠ 0)
    (f g : C → ℂ) (i : Fin m) (j : Fin n) :
    twoMarks (pairMatrix Ω l z) f g i j / trace (pairMatrix Ω l z ^ m) =
      twoMarks (pairMatrix Ψ l z) f g j i / trace (pairMatrix Ψ l z ^ n) := by
  rw [pairMatrix_rotate_two Ω Ψ l z hΨ, pairMatrix_rotate Ω Ψ
    (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.pos_of_ne_zero (NeZero.ne _)) l z hΨ,
    mul_div_mul_left _ _ (div_ne_zero (pow_ne_zero _ hΨ) (pow_ne_zero _ hΩ))]

end Quench.Potts
