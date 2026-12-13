module

public import Mbl.Sun.Step
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Adding a physical spin

The Hilbert space doubles with each step. The old observables are
tensored with the identity. The coupling is an arbitrary Hermitian
matrix reversing the new sign.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex MeasureTheory Mbl.Memory
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two values of the physical spin. -/
def polarity (s : Bool) : ℝ := if s then 1 else -1

theorem polarity_cases (s : Bool) : polarity s = 1 ∨ polarity s = -1 := by
  cases s <;> simp [polarity]

/-- Embed an old observable after adding a spin. -/
def extend (A : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  A ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- The new spin observable. -/
def spin (ι : Type*) [DecidableEq ι] : Matrix (ι × Bool) (ι × Bool) ℂ :=
  realDiag (fun i => polarity i.2)

variable {A H U : Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem extend_star (A : Matrix ι ι ℂ) : star (extend A) = extend (star A) := by
  simp only [extend, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq ι] in
theorem extend_mul (A H : Matrix ι ι ℂ) : extend (A * H) = extend A * extend H := by
  rw [extend, extend, extend, ← mul_kronecker_mul, one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem extend_sub (A H : Matrix ι ι ℂ) : extend (A - H) = extend A - extend H := by
  ext i j
  simp [extend, kroneckerMap_apply, sub_mul]

omit [Fintype ι] in
theorem extend_one : extend (1 : Matrix ι ι ℂ) = 1 := one_kronecker_one

omit [Fintype ι] [DecidableEq ι] in
theorem extend_hermitian (hA : A.IsHermitian) : (extend A).IsHermitian := by
  change star (extend A) = _
  rw [extend_star, hA.isSelfAdjoint.star_eq]

theorem extend_unitary (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    extend U ∈ unitary (Matrix (ι × Bool) (ι × Bool) ℂ) := by
  rw [Unitary.mem_iff, extend_star, ← extend_mul, ← extend_mul,
    (Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hU).2, extend_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] in
theorem extend_hsSq (A : Matrix ι ι ℂ) : hsSq (extend A) = hsSq A := by
  rw [hsSq, extend_star, ← extend_mul, extend, trace_kronecker, hsSq]
  simp only [trace_one, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, mul_re, re_ofNat, im_ofNat, mul_zero, sub_zero]
  ring

omit [Fintype ι] in
theorem spin_hermitian : (spin ι).IsHermitian := by
  ext i j
  by_cases he : i = j <;> simp [spin, realDiag, he, Ne.symm]

theorem spin_square : spin ι * spin ι = 1 := by
  ext i j
  by_cases he : i = j
  · subst j
    rcases polarity_cases i.2 with h|h <;> simp [spin, realDiag, h]
  · simp [spin, realDiag, he]

omit [Fintype ι] in
theorem extend_diag (e : ι → ℝ) :
    extend (realDiag e) = realDiag (fun i => e i.1) := by
  unfold extend realDiag
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  simp only [mul_one]

theorem extend_dress (b : ι → ℝ) :
    extend (dress U b) = dress (extend U) (fun i => b i.1) := by
  rw [dress, extend_mul, extend_mul, extend_diag, ← extend_star, dress]

theorem extend_spectral {e : ι → ℝ} (he : coords U H = realDiag e) :
    coords (extend U) (extend H) = realDiag (fun i => e i.1) := by
  rw [← extend_diag, ← he, coords, coords, extend_star, ← extend_mul, ← extend_mul]


theorem spin_commute (U : Matrix ι ι ℂ) : Commute (spin ι) (extend U) := by
  show spin ι * extend U = extend U * spin ι
  ext i j
  by_cases h : i.2 = j.2 <;>
    simp [spin, realDiag, diagonal_mul, mul_diagonal, extend, kroneckerMap_apply,
      Matrix.one_apply, h, mul_comm]

theorem spin_dress (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    dress (extend U) (fun i => polarity i.2) = spin ι := by
  change extend U * spin ι * star (extend U) = _
  rw [← (spin_commute U).eq, Matrix.mul_assoc, (Unitary.mem_iff.mp (extend_unitary hU)).2,
    mul_one]

theorem eigen_column (hU : U ∈ unitary (Matrix ι ι ℂ))
    {e : ι → ℝ} (he : coords U H = realDiag e) (i : ι) :
    H *ᵥ column U i = (e i : ℂ) • column U i := by
  have h : H * U = U * realDiag e := by
    rw [← he, coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (Unitary.mem_iff.mp hU).2, one_mul]
  rw [← column_mul, h]
  funext j
  simp [column, realDiag, mul_diagonal, mul_comm]

/-- Couplings may be chosen arbitrarily between the two eigenspaces
of the added sign. -/
structure Reverses (W : Matrix (ι × Bool) (ι × Bool) ℂ) : Prop where
  herm : W.IsHermitian
  anticommute : spin ι * W = -(W * spin ι)

/-- Turn a simultaneous diagonalization of the two old spin blocks
into the field-dependent step used in the averaging estimate. -/
def couple {A P : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.IsHermitian) (hP : P ∈ unitary (Matrix (ι × Bool) (ι × Bool) ℂ))
    {e : ι × Bool → ℝ} (he : coords P A = realDiag e)
    (hz : dress P (fun i => polarity i.2) = spin ι) (hW : Reverses W) :
    Step (ι × Bool) where
  H := A + W
  W := W
  S := spin ι
  U := P
  d := e
  σ := fun i => polarity i.2
  herm := hA.add hW.herm
  sign := spin_hermitian
  square := spin_square
  basis := hP
  slopes i := polarity_cases i.2
  spin i := by
    apply eigen_column hP (e := fun i => polarity i.2)
    rw [← hz, dress_coords hP]
  source i := by
    rw [add_mulVec, eigen_column hP he]
  flip i := by
    have h : spin ι *ᵥ column P i = (polarity i.2 : ℂ) • column P i := by
      apply eigen_column hP (e := fun i => polarity i.2)
      rw [← hz, dress_coords hP]
    rw [mulVec_mulVec, hW.anticommute, neg_mulVec, ← mulVec_mulVec, h,
      mulVec_smul, neg_smul]

def attach (hH : H.IsHermitian) (hU : U ∈ unitary (Matrix ι ι ℂ))
    {e : ι → ℝ} (he : coords U H = realDiag e) (hW : Reverses W) :
    Step (ι × Bool) :=
  couple (extend_hermitian hH) (extend_unitary hU) (extend_spectral he) (spin_dress hU) hW

/-- The Hamiltonian with a physical spin appended. -/
def grow (H : Matrix ι ι ℂ) (W : Matrix (ι × Bool) (ι × Bool) ℂ) (h : ℝ) :=
  extend H + W + (h : ℂ) • spin ι

theorem grow_hermitian (hH : H.IsHermitian) (hW : Reverses W) (h : ℝ) :
    (grow H W h).IsHermitian :=
  ((extend_hermitian hH).add hW.herm).add
    (spin_hermitian.smul (show IsSelfAdjoint (h : ℂ) by simp [IsSelfAdjoint]))

end Mbl.Sun
