import Gacs.DensitySpectrum

/-!
# The operator Schmidt rank bound for any bipartite density matrix

No spectrum, rank hypothesis or basis choice is required as input.
The finite entropy is the von Neumann entropy in spectral form with
the zero convention of the real logarithm.
-/

noncomputable section
namespace Gacs.Correlation

open Matrix Finset
open Gacs.Erasure (entropy)
open scoped ComplexOrder Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def vonNeumann {M : Matrix I I ℂ} (h : M.IsHermitian) := entropy h.eigenvalues

def mutualInfo {M : Matrix (I × J) (I × J) ℂ} (h : M.IsHermitian) :=
  vonNeumann (fst_hermitian M h) + vonNeumann (snd_hermitian M h) - vonNeumann h

theorem log_rank_mono {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact le_rfl
    · rw [Nat.cast_zero,Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn))
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem mutual_le_log_rank {M : Matrix (I × J) (I × J) ℂ}
    (h : M.PosSemidef) (ht : M.trace = 1) :
    mutualInfo h.isHermitian ≤ Real.log (regroup M).rank := by
  let hL := fst_hermitian M h.isHermitian
  let hR := snd_hermitian M h.isHermitian
  let U := eigenRows hL
  let V := eigenRows hR
  let W := U ⊗ₖ V
  obtain ⟨A,ha,hp⟩ := purify h
  let B := W * A
  have he : B * Bᴴ = W * M * Wᴴ := by
    unfold B
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc W A Aᴴ,ha]
  have hf : FullSpectra B h.isHermitian.eigenvalues hL.eigenvalues hR.eigenvalues := by
    refine ⟨rows_of_diag ?_,cols_of_diag ?_,joint_of_diag ?_,spectral_total _ ht⟩
    · rw [he,fst_change M U V (eigenRows.unit hR)]
      exact eigenRows.diag hL
    · rw [he,snd_change M U V (eigenRows.unit hL)]
      exact eigenRows.diag hR
    · have hu : Wᴴ * W = 1 := local_unit U V (eigenRows.unit hL) (eigenRows.unit hR)
      unfold B
      rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W A,hu,Matrix.one_mul,hp]
  refine hf.information.trans (log_rank_mono ?_)
  rw [he]
  exact rank_change M U V

theorem mutual_le_bond {M : Matrix (I × J) (I × J) ℂ}
    (h : M.PosSemidef) (ht : M.trace = 1)
    {R : Type*} [Fintype R] (X : R → Matrix I I ℂ) (Y : R → Matrix J J ℂ)
    (terms : ∀ i j k l, M (i,j) (k,l) = ∑ r, X r i k * Y r j l) :
    mutualInfo h.isHermitian ≤ Real.log (Fintype.card R) := by
  let A : Matrix (I × I) R ℂ := Matrix.of fun i r => X r i.1 i.2
  let B : Matrix R (J × J) ℂ := Matrix.of fun r j => Y r j.1 j.2
  have he : regroup M = A*B := by
    ext i j
    exact terms _ _ _ _
  refine (mutual_le_log_rank h ht).trans (log_rank_mono ?_)
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Gacs.Correlation
