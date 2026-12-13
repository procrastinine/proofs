module

public import Quench.Potts.RingProduct

/-!
# A polynomial transfer without poles

In each factor of the row there are two linear forms in the bond
weights. Keeping their common scale avoids division by the first weight
at a zero. Transposition exchanges the two weights, with one translation
of the physical row.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {J : Type*} [Fintype J] (C : Type*) [Fintype C] [DecidableEq C]
  (s : Equiv.Perm J) {K : Type*}

/-- Homogeneous coordinates, with the second weight divided by √q. -/
def homogeneous [CommSemiring K] (a d : K) : Matrix (J → C) (J → C) K :=
  Matrix.of fun b c => ∏ i, (a * (if c i = b i then 1 else 0) + d) *
    (a + (Fintype.card C : K) * d * (if c (s i) = b i then 1 else 0))

theorem homogeneous_mul [CommSemiring K] (a d e : K) :
    homogeneous C s (e * a) (e * d) =
      e ^ (2 * Fintype.card J) • homogeneous C s a d := by
  ext b c
  simp only [homogeneous, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [pow_mul, ← card_univ (α := J), ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

theorem homogeneous_one [CommSemiring K] (r : K) :
    homogeneous C s 1 r = transfer C s r := by
  ext b c
  simp only [homogeneous, transfer, Matrix.of_apply, one_mul]

theorem homogeneous_scale [CommSemiring K] (a r : K) :
    homogeneous C s a (a * r) = a ^ (2 * Fintype.card J) • transfer C s r := by
  simpa only [mul_one, homogeneous_one] using homogeneous_mul C s 1 r a

theorem homogeneous_transfer [Field K] {a : K} (ha : a ≠ 0) (d : K) :
    homogeneous C s a d = a ^ (2 * Fintype.card J) • transfer C s (d / a) := by
  simpa only [mul_div_cancel₀ d ha] using homogeneous_scale C s a (d/a)

theorem homogeneous_transpose [Field K] (D a d : K)
    (h : D^2 = (Fintype.card C : K)) (hD : D ≠ 0) (b c : J → C) :
    (homogeneous C s a d)ᵀ b c = homogeneous C s (D*d) (a/D) (b ∘ s) c := by
  simp only [Matrix.transpose_apply, homogeneous, Matrix.of_apply, Function.comp_apply,
    prod_mul_distrib, ← h]
  rw [Equiv.prod_comp s (fun i =>
    D*d + D^2 * (a/D) * (if c i = b i then 1 else 0))]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [eq_comm]
  field_simp
  ring

/-- The two trigonometric weights exchanged without any restriction on
their zeros. -/
theorem homogeneous_reflect [Field K] (D a d : K)
    (h : D^2 = (Fintype.card C : K)) (hD : D ≠ 0) (b c : J → C) :
    (homogeneous C s a (d/D))ᵀ b c = homogeneous C s d (a/D) (b ∘ s) c := by
  rw [homogeneous_transpose C s D _ _ h hD, mul_div_cancel₀ _ hD]

end Quench.Potts
end
