module

public import Quench.Potts.RowAdjoint
public import Quench.Potts.Analytic.StripSine
public import Quench.Potts.InversionRemainder

/-!
# The inversion remainder on an imaginary argument

The negative angle gives the complex conjugate weight there. Acting on
an eigenvector reduces inversion to the square of the modulus of the
transfer eigenvalue, with the identity subtracted.
-/

@[expose] public section
noncomputable section

open Matrix
namespace Quench.Potts

namespace Inversion

theorem wave_conjugate (l : ℝ) (z : ℂ) : wave l (star z) = star (wave l z) := by
  unfold wave
  split
  · rfl
  rw [Complex.star_def, ← Complex.sin_conj, map_mul,
    Complex.conj_ofReal]

theorem weight_conjugate (l : ℝ) (z : ℂ) : weight l (star z) = star (weight l z) := by
  have he : 1 - star z = star (1-z) := by rw [star_sub, star_one]
  rw [weight, weight, he, wave_conjugate, wave_conjugate]
  simp [← Complex.cos_conj]

theorem weight_imaginary (l : ℝ) {z : ℂ} (h : z.re = 0) :
    weight l (-z) = star (weight l z) := by
  have hz : -z = star z := by
    apply Complex.ext <;> simp [h]
  rw [hz, weight_conjugate]

end Inversion

open Inversion

namespace RowLine

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ}
  (L : RowLine C (finRotate n))

theorem remainder_eigen (u r : ℂ) :
    remainder C n u r *ᵥ L.v =
      (star (L.value (transfer C (finRotate n) (star u))) *
        L.value (transfer C (finRotate n) r) - 1) • L.v := by
  have ht := L.transfer_transpose (star u)
  rw [star_star] at ht
  rw [remainder, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    L.transfer_eigen, Matrix.mulVec_smul, ht, smul_smul, mul_comm,
    sub_smul, one_smul]

theorem imaginary_value (l : ℝ) {z : ℂ} (h : z.re = 0) :
    L.value (remainder C n (weight l (-z)) (weight l z)) =
      ((‖L.value (transfer C (finRotate n) (weight l z))‖^2 : ℝ) : ℂ) - 1 := by
  rw [weight_imaginary l h, L.value_eq (L.remainder_eigen _ _),
    star_star, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem imaginary_eigen (l : ℝ) {z : ℂ} (h : z.re = 0) :
    remainder C n (weight l (-z)) (weight l z) *ᵥ L.v =
      (((‖L.value (transfer C (finRotate n) (weight l z))‖^2 : ℝ) : ℂ) - 1) • L.v := by
  rw [← L.imaginary_value l h, L.value_eq (L.remainder_eigen _ _), L.remainder_eigen]

end RowLine

end Quench.Potts
end
