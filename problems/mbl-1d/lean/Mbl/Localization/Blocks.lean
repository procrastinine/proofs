module

public import Mbl.Localization.SpinMemory
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Assembling spin memory across conserved sectors

For sectors of equal dimension a block-diagonal matrix acts on the
tensor product of one sector with the space of sector labels. Uniform
bounds transfer to the full operator norm, even for a large number of
sectors. Arbitrary energy shifts of the sectors do not affect the
conservation law.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator

namespace Blocks

variable {Ω κ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ]
    {H Z Q W : Ω → Matrix κ κ ℂ} {ε : ℝ}

/-- Embedding a family of matrices into the larger algebra. -/
def embed (Ω κ : Type*) [Fintype Ω] [DecidableEq Ω] [Fintype κ] [DecidableEq κ] :
    (Ω → Matrix κ κ ℂ) →⋆ₙₐ[ℂ] Matrix (κ × Ω) (κ × Ω) ℂ where
  toFun := Matrix.blockDiagonal
  map_smul' := Matrix.blockDiagonal_smul
  map_zero' := Matrix.blockDiagonal_zero
  map_add' := Matrix.blockDiagonal_add
  map_mul' := Matrix.blockDiagonal_mul
  map_star' A := (Matrix.blockDiagonal_conjTranspose A).symm

/-- Uniform operator bounds on the individual sectors control the
operator on the full Hilbert space. -/
theorem norm_le (hε : 0 ≤ ε) (h : ∀ τ, ‖H τ‖ ≤ ε) : ‖blockDiagonal H‖ ≤ ε :=
  (NonUnitalStarAlgHom.norm_apply_le (embed Ω κ) H).trans
    ((pi_norm_le_iff_of_nonneg hε).mpr h)

omit [Fintype Ω] [Fintype κ] [DecidableEq κ] in
theorem hermitian (h : ∀ τ, (H τ).IsHermitian) : (blockDiagonal H).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose, (h _).eq]

theorem square (h : ∀ τ, H τ * H τ = 1) : blockDiagonal H * blockDiagonal H = 1 := by
  rw [← Matrix.blockDiagonal_mul]
  simp_rw [h]
  exact Matrix.blockDiagonal_one

omit [DecidableEq κ] in
theorem commute (h : ∀ τ, Commute (H τ) (Q τ)) : Commute (blockDiagonal H) (blockDiagonal Q) := by
  change blockDiagonal H * blockDiagonal Q = blockDiagonal Q * blockDiagonal H
  rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  simp_rw [(h _).eq]

theorem block_unitary (h : ∀ τ, W τ ∈ unitary (Matrix κ κ ℂ)) :
    blockDiagonal W ∈ unitary (Matrix (κ × Ω) (κ × Ω) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  have hl (τ : Ω) : (W τ)ᴴ * W τ = 1 := (Unitary.mem_iff.mp (h τ)).1
  have hr (τ : Ω) : W τ * (W τ)ᴴ = 1 := (Unitary.mem_iff.mp (h τ)).2
  simp_rw [hl, hr]
  exact ⟨Matrix.blockDiagonal_one, Matrix.blockDiagonal_one⟩

omit [DecidableEq κ] in
theorem block_coords (W H : Ω → Matrix κ κ ℂ) :
    coords (blockDiagonal W) (blockDiagonal H) = blockDiagonal (fun τ => coords (W τ) (H τ)) := by
  rw [coords, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose,
    ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  rfl

/-- Direct sum of Hamiltonians, allowing an arbitrary real energy shift
for each sector. -/
def hamiltonian (H : Ω → Matrix κ κ ℂ) (c : Ω → ℝ) : Matrix (κ × Ω) (κ × Ω) ℂ :=
  blockDiagonal (fun τ => H τ + c τ • (1 : Matrix κ κ ℂ))

omit [Fintype Ω] [Fintype κ] in
theorem hamiltonian_hermitian (h : ∀ τ, (H τ).IsHermitian) (c : Ω → ℝ) :
    (hamiltonian H c).IsHermitian :=
  hermitian (fun τ => (h τ).add (Matrix.isHermitian_one.smul (star_trivial (c τ))))

theorem hamiltonian_commute (h : ∀ τ, Commute (H τ) (Q τ)) (c : Ω → ℝ) :
    Commute (hamiltonian H c) (blockDiagonal Q) :=
  commute (fun τ => (h τ).add_left ((Commute.one_left _).smul_left _))

/-- The direct sum of diagonalizers adds the scalar sector shifts to
the many-body energies. -/
theorem hamiltonian_levels {E : Ω → κ → ℝ}
    (hw : ∀ τ, W τ ∈ unitary (Matrix κ κ ℂ))
    (he : ∀ τ, coords (W τ) (H τ) = realDiag (E τ)) (c : Ω → ℝ) :
    coords (blockDiagonal W) (hamiltonian H c) =
      realDiag (fun y => E y.2 y.1 + c y.2) := by
  have hs (τ : Ω) : coords (W τ) (H τ + c τ • (1 : Matrix κ κ ℂ)) =
      realDiag (fun x => E τ x + c τ) := by
    have ht : coords (W τ) (H τ + c τ • (1 : Matrix κ κ ℂ)) =
        coords (W τ) (H τ) + c τ • coords (W τ) 1 := by
      simp only [coords, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [ht, he τ, coords_one (hw τ)]
    ext i j
    by_cases h : i = j
    · subst j
      simp [realDiag, Complex.real_smul]
    · simp [realDiag, h]
  rw [hamiltonian, block_coords]
  simp_rw [hs]
  exact Matrix.blockDiagonal_diagonal (fun τ x => ((E τ x + c τ : ℝ) : ℂ))

/-- A uniform spin-memory estimate in every sector gives the same
operator-norm and tracial bounds on the full quantum system. -/
theorem memory [Nonempty Ω] [Nonempty κ] (hh : ∀ τ, (H τ).IsHermitian)
    (hz : ∀ τ, (Z τ).IsHermitian) (hzz : ∀ τ, Z τ * Z τ = 1)
    (h : ∀ τ, SpinMemory (H τ) (Z τ) (Q τ) ε) (c : Ω → ℝ) :
    SpinMemory (hamiltonian H c) (blockDiagonal Z) (blockDiagonal Q) ε := by
  refine spinMemory_of_close (hamiltonian_hermitian hh c) (hermitian hz) (square hzz)
    (hermitian fun τ => (h τ).hermitian) (square fun τ => (h τ).square) ?_
    (hamiltonian_commute (fun τ => (h τ).conserved) c) ?_
  · simp only [Matrix.trace_blockDiagonal, (h _).traceless, Finset.sum_const_zero]
  · rw [← Matrix.blockDiagonal_sub]
    exact norm_le ((norm_nonneg _).trans (h (Classical.arbitrary Ω)).distance)
      (fun τ => (h τ).distance)

end Blocks

end Mbl.Localization
