module

public import Mbl.Localization.Heavy.Divisor
public import Mbl.Localization.Entanglement.Approximation
public import Mbl.TraceBasis.Assignment

/-!
# Matching the spectra of nearby Hermitian matrices

A row of the mixed residual bounds the distance from a reference
eigenvalue to the perturbed spectrum. With separation larger than
twice the residual, every row selects a different eigenvalue.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} [Fintype I] [DecidableEq I] {E F : I → ℝ}
    {A B U V W : Matrix I I ℂ} {δ η : ℝ}

lemma row_square (A : Matrix I I ℂ) (i : I) : ∑ j, ‖A i j‖^2 ≤ ‖A‖^2 := by
  simpa only [mul_one, conjTranspose_apply, norm_star, l2_opNorm_conjTranspose] using
    Entanglement.column_bound Aᴴ (V := 1) (one_mem _) i

lemma row_unit (hw : W ∈ unitary (Matrix I I ℂ)) (i : I) : ∑ j, ‖W i j‖^2 = 1 := by
  have h := Entanglement.gram_column_norm Wᴴ i
  rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose, (Unitary.mem_iff.mp hw).2,
    one_apply_eq, Complex.one_re] at h
  simpa only [Matrix.star_apply, norm_star] using h

lemma residual_entry (E F : I → ℝ) (W : Matrix I I ℂ) (i j : I) :
    (realDiag E * W - W * realDiag F) i j = ((E i - F j : ℝ) : ℂ) * W i j := by
  rw [Matrix.sub_apply, realDiag, realDiag, diagonal_mul, mul_diagonal,
    Complex.ofReal_sub, sub_mul, mul_comm _ (F j:ℂ)]

theorem nearest (hw : W ∈ unitary (Matrix I I ℂ))
    (hr : ‖realDiag E * W - W * realDiag F‖ ≤ η) (i : I) :
    ∃ j, |E i - F j| ≤ η := by
  have hη := (norm_nonneg _).trans hr
  let f := fun j => |E i - F j|
  obtain ⟨j,_,hj⟩ := univ.exists_min_image f ⟨i,mem_univ _⟩
  refine ⟨j,le_of_sq_le_sq ?_ hη⟩
  have hb := (row_square _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hr 2)
  simp only [residual_entry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hb
  refine le_trans ?_ hb
  conv_lhs => rw [← mul_one (|E i - F j|^2), ← row_unit hw i, Finset.mul_sum]
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hj k hk) _) (sq_nonneg _)

/-- A small residual and a separated reference spectrum suffice.
The new spectrum need not be assumed simple in advance. -/
theorem match_levels (hw : W ∈ unitary (Matrix I I ℂ))
    (hr : ‖realDiag E * W - W * realDiag F‖ ≤ η)
    (hd : ∀ i j, i ≠ j → δ ≤ |E i - E j|) (he : 2*η < δ) :
    ∃ p : Equiv.Perm I, ∀ i, |E i - F (p i)| ≤ η := by
  choose p hp using nearest hw hr
  have hi : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hh := abs_sub_le (E i) (F (p i)) (E j)
    rw [abs_sub_comm (F (p i)) (E j), hij] at hh
    have hi := hp i
    rw [hij] at hi
    linarith [hp j,hd i j hne]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

lemma residual_norm (hu : U ∈ unitary (Matrix I I ℂ)) (hv : V ∈ unitary (Matrix I I ℂ))
    (ha : coords U A = realDiag E) (hb : coords V B = realDiag F) :
    ‖realDiag E * (star U * V) - star U * V * realDiag F‖ = ‖A - B‖ := by
  rw [← ha, ← hb, coords, coords, Matrix.mul_assoc (star U * A),
    ← Matrix.mul_assoc U, (Unitary.mem_iff.mp hu).2, one_mul,
    ← Matrix.mul_assoc _ _ V, ← Matrix.mul_assoc _ (star V) B,
    Matrix.mul_assoc (star U) V (star V), (Unitary.mem_iff.mp hv).2, mul_one,
    ← Matrix.sub_mul, ← Matrix.mul_sub, CStarRing.norm_mul_mem_unitary _ hv,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu)]

lemma permute_basis (p : Equiv.Perm I) (hv : V ∈ unitary (Matrix I I ℂ))
    (hb : coords V B = realDiag F) :
    V.submatrix id p ∈ unitary (Matrix I I ℂ) ∧
    coords (V.submatrix id p) B = realDiag (F ∘ p) := by
  refine ⟨TraceBasis.permute_unitary hv p, ?_⟩
  ext i j
  have he := congrArg (fun X : Matrix I I ℂ => X (p i) (p j)) hb
  simpa only [coords, Matrix.mul_apply, Matrix.star_apply, submatrix_apply, id_eq,
    realDiag, diagonal_apply, p.injective.eq_iff, Function.comp_apply] using he

end Mbl.Localization.Heavy
