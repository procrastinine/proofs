module

public import Kpz.Profile.WaveUniformDistance
public import Kpz.Profile.WaveUniformEigen

/-!
# The inverse of a projection on one pair of subspaces

Write X for the restriction of the frame map to a block. If B
projects from the image subspace back to the original summand,
then X B is an isometry. This identity suffices to compare the
singular values of X with inverse Gram diagonals for B and for
the submatrices obtained by deleting columns from B.
-/

@[expose] public section

noncomputable section

open Matrix Real Set MeasureTheory
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n k : ℕ} {X : Matrix (Fin n) (Fin k) ℂ} {B : SquareMatrix k}

def lengths (X : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) :=
  √(eigen (Xᴴ * X) i.val)

lemma lengths_sorted (X : Matrix (Fin n) (Fin k) ℂ) : Antitone (lengths X) := by
  have h := (eigen_basis (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian).1
  exact fun i j hij => Real.sqrt_le_sqrt (h i.isLt j.isLt hij)

lemma lengths_measurable {Ξ : Type*} [MeasurableSpace Ξ] {A : Ξ → Matrix (Fin n) (Fin k) ℂ}
    (hm : ∀ i j, Measurable (fun ξ => A ξ i j)) (i : Fin k) :
    Measurable (fun ξ => lengths (A ξ) i) := by
  apply Measurable.sqrt
  apply eigen_measurable
  intro a b
  simp only [Matrix.mul_apply,conjTranspose_apply]
  exact Finset.measurable_sum _ fun j _ => (continuous_star.measurable.comp (hm j a)).mul (hm j b)

lemma lengths_basis (X : Matrix (Fin n) (Fin k) ℂ) :
    ∃ U : SquareMatrix k, Uᴴ * U = 1 ∧ Uᴴ * (Xᴴ * X) * U = diagSq (lengths X) := by
  obtain ⟨_,U,hu,he⟩ := eigen_basis (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  refine ⟨U,hu,he.trans ?_⟩
  have hp := (Matrix.posSemidef_conjTranspose_mul_self X).conjTranspose_mul_mul_same U
  rw [he] at hp
  unfold diagSq
  congr 1
  funext i
  have hh := hp.diag_nonneg (i := i)
  rw [diagonal_apply_eq] at hh
  have hh' : 0 ≤ eigen (Xᴴ * X) i.val := (Complex.nonneg_iff.mp hh).1
  rw [lengths,Real.sq_sqrt hh']

def retained (B : SquareMatrix k) (j : ℕ) := B * frame (Nat.sub_le k j)

def inverseEntry (B : SquareMatrix k) (j : ℕ) (i : Fin (k-j)) :=
  (((retained B j)ᴴ * retained B j)⁻¹ i i).re

lemma retained_zero (B : SquareMatrix k) : retained B 0 = B := by
  have he : frame (Nat.sub_le k 0) = (1 : SquareMatrix k) := by rfl
  rw [retained,he,Matrix.mul_one]

def Projection (X : Matrix (Fin n) (Fin k) ℂ) (B : SquareMatrix k) : Prop :=
  (X*B)ᴴ * (X*B) = 1

lemma Projection.diagonal (h : Projection X B) :
    ∃ U : SquareMatrix k, Uᴴ * U = 1 ∧
      (Uᴴ*B)ᴴ * diagSq (lengths X) * (Uᴴ*B) = 1 := by
  obtain ⟨U,hu,he⟩ := lengths_basis X
  refine ⟨U,hu,?_⟩
  have hv := mul_eq_one_comm.mp hu
  have hh : U * diagSq (lengths X) * Uᴴ = Xᴴ * X := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,
      Matrix.mul_assoc,hv,Matrix.mul_one]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc Bᴴ,← Matrix.mul_assoc,
    Matrix.mul_assoc Bᴴ _ Uᴴ]
  simp only [Matrix.mul_assoc] at hh h ⊢
  rw [← Matrix.mul_assoc (diagSq _),← Matrix.mul_assoc U,hh]
  simpa only [Projection,conjTranspose_mul,Matrix.mul_assoc] using h

lemma Projection.subspace (h : Projection X B) (j : ℕ) :
    ∃ W : Matrix (Fin k) (Fin (k-j)) ℂ,
      Wᴴ * diagSq (lengths X) * W = 1 ∧ Wᴴ * W = (retained B j)ᴴ * retained B j := by
  obtain ⟨U,hu,he⟩ := h.diagonal
  refine ⟨Uᴴ * retained B j,?_,?_⟩
  · rw [retained,← Matrix.mul_assoc Uᴴ B,conjTranspose_mul,
      Matrix.mul_assoc _ (Uᴴ * B)ᴴ,← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (Uᴴ * B),he,Matrix.mul_one,frame_iso]
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ U Uᴴ,mul_eq_one_comm.mp hu,Matrix.mul_one]

lemma Projection.nonneg (h : Projection X B) (j : ℕ) (i : Fin (k-j)) :
    0 ≤ inverseEntry B j i := by
  obtain ⟨W,he,hw⟩ := h.subspace j
  have hp := (left_gram he).inv.posSemidef.diag_nonneg (i := i)
  rw [hw] at hp
  exact (Complex.nonneg_iff.mp hp).1

lemma Projection.delete (h : Projection X B) {j : ℕ} (hj : j ≤ k) {u : ℝ} (hu : 1 ≤ u) :
    ((∑ i, Groups.hit u (lengths X i)) - j) * u^2 ≤ ∑ i, inverseEntry B j i := by
  obtain ⟨W,he,hw⟩ := h.subspace j
  have hh := colSpace_count he (Nat.sub_add_cancel hj) hu
  simpa only [hw,trace,Complex.re_sum,diag_apply,inverseEntry] using hh

lemma Projection.square (h : Projection X B) :
    (∑ i, lengths X i ^ 2) = ∑ i, inverseEntry B 0 i := by
  obtain ⟨W,he,hw⟩ := h.subspace 0
  have hp := left_gram he
  have hv := colSpace_weighted he
  have hi : IsUnit (Wᴴ * W).det := isUnit_iff_ne_zero.mpr
    ((Matrix.posSemidef_conjTranspose_mul_self W).posDef_iff_det_ne_zero.mp hp)
  have hW : colSpace W = 1 := by
    rw [colSpace,Matrix.mul_assoc]
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hi]
  simpa only [hW,hw,Matrix.one_apply_eq,Complex.one_re,mul_one,trace,Complex.re_sum,
    diag_apply,inverseEntry] using hv

end Kpz.Profile.UniformColour.Certificate.Angular
