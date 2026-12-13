module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Real orthonormal eigenbases

A common representation for the eigenvalues and eigenvectors of finite
real Hamiltonians makes it possible to use both bases obtained from the
spectral theorem and explicit bases chosen for a particular model.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- A complete real orthonormal eigenbasis. The mode label comes first. -/
structure Modes (H : Matrix I I ℝ) where
  energy : I → ℝ
  entry : I → I → ℝ
  eigen : ∀ a, H *ᵥ entry a = energy a • entry a
  orthogonal : ∀ a b, ∑ i, entry a i * entry b i = if a = b then 1 else 0
  complete : ∀ i j, ∑ a, entry a i * entry a j = if i = j then 1 else 0

/-- The spectral theorem supplies a basis, including at multiple eigenvalues. -/
def spectral {H : Matrix I I ℝ} (h : H.IsHermitian) : Modes H where
  energy := h.eigenvalues
  entry a := (h.eigenvectorBasis a).ofLp
  eigen := h.mulVec_eigenvectorBasis
  orthogonal a b := by
    have he := h.eigenvectorBasis.inner_eq_ite b a
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    simpa only [dotProduct, Pi.star_apply, star_trivial, eq_comm] using he
  complete i j := by
    have he := h.eigenvectorBasis.sum_inner_mul_inner (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, eq_comm] using he

/-- One choice of the one-particle modes as functions of the fields. -/
def modeBasis {A : Matrix I I ℝ} (hA : A.IsHermitian) (x : I → ℝ) : Modes (A + diagonal x) :=
  spectral (hA.add (Matrix.isHermitian_diagonal x))

end Mbl.Localization
