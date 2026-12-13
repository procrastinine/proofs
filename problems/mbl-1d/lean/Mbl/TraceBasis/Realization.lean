module

public import Mbl.TraceBasis.Rounding
public import Mbl.Localization.Polarization

/-!
# Realizing a prescribed partition of the identity

The rounding theorem applied to a projective measurement gives zero
loss. Each column of the resulting basis is therefore in the exact
range of the corresponding projection. Orthogonality then identifies
every projection, including outcomes of rank zero.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {A : I → Matrix K K ℂ} {U : Matrix K K ℂ}

lemma Measurement.column_bounds (h : Measurement A) (hU : U ∈ unitary (Matrix K K ℂ))
    (i : I) (j : K) :
    0 ≤ (coords U (A i) j j).re ∧ (coords U (A i) j j).re ≤ 1 := by
  have hl := diagonal_le (coords_mono U (h.positive i).nonneg) j
  have hu := diagonal_le (coords_mono U (h.le_one i)) j
  rw [coords_one hU] at hu
  exact ⟨by simpa [coords] using hl, by simpa using hu⟩

variable [DecidableEq I] {l : K → I}

lemma Measurement.exact_columns (h : Measurement A)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hl : loss A (partition U l) ≤ 0) (j : K) :
    (coords U (A (l j)) j j).re = 1 := by
  have : Nonempty K := ⟨j⟩
  rw [loss_partition _ hU, div_le_iff₀ (by positivity), zero_mul] at hl
  have hn (k : K) : 0 ≤ 1 - (coords U (A (l k)) k k).re :=
    sub_nonneg.mpr (h.column_bounds hU _ _).2
  have he := (Finset.single_le_sum (fun k _ => hn k) (mem_univ j)).trans hl
  linarith [hn j]

lemma Projective.fixed_column (h : Projective A) (hU : U ∈ unitary (Matrix K K ℂ))
    (hl : loss A (partition U l) ≤ 0) (j k : K) :
    (A (l j) * U) k j = U k j := by
  let B := 1 - A (l j)
  have hs : star B = B := by
    unfold B
    rw [star_sub, star_one, (h.positive (l j)).isHermitian.isSelfAdjoint.star_eq]
  have he : B * B = B := by
    unfold B
    rw [sub_mul, one_mul, mul_sub, h.idempotent, mul_one, sub_self, sub_zero]
  have hm : star (B * U) * (B * U) = coords U B := by
    rw [star_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc B B, he, coords, Matrix.mul_assoc]
  have ht := Mbl.Localization.column_mass (B * U) j
  rw [hm, show B = 1 - A (l j) from rfl, coords_sub, coords_one hU, Matrix.sub_apply,
    Matrix.one_apply_eq, Complex.sub_re, Complex.one_re, h.exact_columns hU hl, sub_self] at ht
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)).mp ht.symm k (mem_univ _)
  rw [Complex.normSq_eq_zero, sub_mul, one_mul, Matrix.sub_apply, sub_eq_zero] at hz
  exact hz.symm

/-- Exact equality of a projective measurement and its zero-loss
rounding in any chosen unitary basis. -/
theorem Projective.eq_of_zero_loss (h : Projective A)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hl : loss A (partition U l) ≤ 0) :
    partition U l = A := by
  funext i
  have he : U * mask l i = A i * U := by
    ext k j
    rw [mask, Matrix.mul_diagonal]
    by_cases hi : l j = i
    · subst i
      simp [h.fixed_column hU hl]
    have hz : (A i * U) k j = (A i * (A (l j) * U)) k j := by
      simp only [Matrix.mul_apply (M := A i), h.fixed_column hU hl]
    rw [← Matrix.mul_assoc, h.orthogonal i _ (Ne.symm hi), zero_mul, Matrix.zero_apply] at hz
    simp [hi, hz]
  rw [partition, he, Matrix.mul_assoc, (Unitary.mem_iff.mp hU).2, mul_one]

/-- Every family of mutually orthogonal projections summing to one
comes from a unitary basis with a label on each column. -/
theorem Projective.realize (h : Projective A) :
    ∃ (U : Matrix K K ℂ) (l : K → I), U ∈ unitary (Matrix K K ℂ) ∧ partition U l = A := by
  obtain ⟨U, l, hu, _, he⟩ := h.toMeasurement.round
  rw [h.loss_self, mul_zero] at he
  exact ⟨U, l, hu, h.eq_of_zero_loss hu he⟩

end Mbl.TraceBasis
