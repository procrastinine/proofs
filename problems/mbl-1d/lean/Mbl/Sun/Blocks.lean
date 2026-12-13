module

public import Mbl.Sun.Tensor

/-!
# Coupling two different old Hamiltonians

Fixing the new spin up or down can give different Hamiltonians on
the old sites, as happens in the presence of longitudinal interactions.
The error in normalized trace before coupling is the average of the two
errors. The field integral remains the same.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex Mbl.Memory
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A U : Bool → Matrix ι ι ℂ} {W : Matrix (ι × Bool) (ι × Bool) ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma block_star (A : Bool → Matrix ι ι ℂ) :
    star (blockDiagonal A) = blockDiagonal (fun s => star (A s)) := by
  simp only [star_eq_conjTranspose, blockDiagonal_conjTranspose]

omit [Fintype ι] [DecidableEq ι] in
theorem block_hermitian (h : ∀ s, (A s).IsHermitian) : (blockDiagonal A).IsHermitian := by
  change star (blockDiagonal A) = _
  rw [block_star]
  exact congrArg blockDiagonal (funext fun s => (h s).isSelfAdjoint.star_eq)

theorem block_unitary (h : ∀ s, U s ∈ unitary (Matrix ι ι ℂ)) :
    blockDiagonal U ∈ unitary (Matrix (ι × Bool) (ι × Bool) ℂ) := by
  rw [Unitary.mem_iff, block_star, ← blockDiagonal_mul, ← blockDiagonal_mul]
  constructor
  · exact (congrArg blockDiagonal (show (fun s => star (U s) * U s) = 1 from
      funext fun s => (Unitary.mem_iff.mp (h s)).1)).trans blockDiagonal_one
  · exact (congrArg blockDiagonal (show (fun s => U s * star (U s)) = 1 from
      funext fun s => (Unitary.mem_iff.mp (h s)).2)).trans blockDiagonal_one

omit [Fintype ι] in
theorem block_diag (e : Bool → ι → ℝ) :
    blockDiagonal (fun s => realDiag (e s)) = realDiag (fun i => e i.2 i.1) :=
  blockDiagonal_diagonal (fun s i => (e s i : ℂ))

theorem block_spectral {e : Bool → ι → ℝ} (h : ∀ s, coords (U s) (A s) = realDiag (e s)) :
    coords (blockDiagonal U) (blockDiagonal A) = realDiag (fun i => e i.2 i.1) := by
  rw [coords, block_star, ← blockDiagonal_mul, ← blockDiagonal_mul, ← block_diag]
  exact congrArg blockDiagonal (funext h)

theorem block_dress (U : Bool → Matrix ι ι ℂ) (e : Bool → ι → ℝ) :
    dress (blockDiagonal U) (fun i => e i.2 i.1) = blockDiagonal (fun s => dress (U s) (e s)) := by
  rw [dress, ← block_diag, block_star, ← blockDiagonal_mul, ← blockDiagonal_mul]
  rfl

theorem block_spin (h : ∀ s, U s ∈ unitary (Matrix ι ι ℂ)) :
    dress (blockDiagonal U) (fun i => polarity i.2) = spin ι := by
  have he : blockDiagonal U * spin ι = spin ι * blockDiagonal U := by
    ext i j
    by_cases hij : i.2 = j.2 <;>
      simp [spin, realDiag, mul_diagonal, diagonal_mul, blockDiagonal_apply, hij, mul_comm]
  change blockDiagonal U * spin ι * star (blockDiagonal U) = _
  rw [he, Matrix.mul_assoc, (Unitary.mem_iff.mp (block_unitary h)).2, mul_one]

omit [DecidableEq ι] in
theorem block_hsSq (A : Bool → Matrix ι ι ℂ) :
    hsSq (blockDiagonal A) = (hsSq (A false) + hsSq (A true)) / 2 := by
  rw [hsSq, block_star, ← blockDiagonal_mul, trace_blockDiagonal]
  simp only [Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, Complex.add_re, hsSq]
  ring

theorem block_error (Z : Matrix ι ι ℂ) (U : Bool → Matrix ι ι ℂ) (e : Bool → ι → ℝ) :
    hsSq (extend Z - dress (blockDiagonal U) (fun i => e i.2 i.1)) =
      (hsSq (Z - dress (U false) (e false)) + hsSq (Z - dress (U true) (e true))) / 2 := by
  rw [block_dress, extend, kronecker_one, ← blockDiagonal_sub, block_hsSq]
  rfl

/-- The two diagonal blocks can differ by an arbitrarily large amount. -/
def join (A : Bool → Matrix ι ι ℂ) (W : Matrix (ι × Bool) (ι × Bool) ℂ) (h : ℝ) :=
  blockDiagonal A + W + (h : ℂ) • spin ι

theorem join_hermitian (hA : ∀ s, (A s).IsHermitian) (hW : Reverses W) (h : ℝ) :
    (join A W h).IsHermitian :=
  ((block_hermitian hA).add hW.herm).add
    (spin_hermitian.smul (show IsSelfAdjoint (h : ℂ) by simp [IsSelfAdjoint]))

omit [Fintype ι] in
theorem join_same (H : Matrix ι ι ℂ) (W : Matrix (ι × Bool) (ι × Bool) ℂ) (h : ℝ) :
    join (fun _ => H) W h = grow H W h := by
  rw [join, grow, extend, kronecker_one]

end Mbl.Sun
