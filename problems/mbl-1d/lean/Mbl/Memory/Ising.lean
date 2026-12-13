module

public import Mbl.Memory.Bounds

/-!
# Finite spins in a transverse field

The longitudinal energy can be any real function on the classical configurations.
A transverse field flips individual spins, with a separate real coefficient
at each site. We use absolute row sums to estimate local matrices even when
the Hilbert space of the entire system is large.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

variable {I : Type*}

/-- A classical spin configuration, with `true` representing spin up. -/
abbrev Bits (I : Type*) := I → Bool

/-- Value of the longitudinal spin at a site. -/
def spin (i : I) (x : Bits I) : ℝ := if x i then 1 else -1

theorem spin_sq (i : I) (x : Bits I) : spin i x * spin i x = 1 := by
  unfold spin
  split <;> norm_num

theorem abs_spin (i : I) (x : Bits I) : |spin i x| = 1 := by
  unfold spin
  split <;> simp

variable [DecidableEq I]

/-- Change only the spin at `i`. -/
def flip (i : I) (x : Bits I) : Bits I := fun j => if j = i then !(x j) else x j

@[simp] theorem flip_same (i : I) (x : Bits I) : flip i x i = !(x i) := by simp [flip]

theorem flip_other {j i : I} (h : j ≠ i) (x : Bits I) : flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip (i : I) (x : Bits I) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_comm (i j : I) (x : Bits I) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [flip, hi, hj] <;> grind

theorem flip_eq_iff (i : I) (x y : Bits I) : flip i x = y ↔ x = flip i y :=
  ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h, flip_flip]⟩

def flipEquiv (i : I) : Bits I ≃ Bits I := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

variable [Fintype I]

/-- Pauli Z, in the configuration basis. -/
def siteZ (i : I) : Matrix (Bits I) (Bits I) ℂ := realDiag (spin i)

/-- Pauli X, the permutation matrix for a spin flip. -/
def siteX (i : I) : Matrix (Bits I) (Bits I) ℂ :=
  Matrix.of fun x y => if flip i x = y then 1 else 0

/-- A possibly inhomogeneous transverse field. -/
def field (V : I → ℝ) : Matrix (Bits I) (Bits I) ℂ :=
  ∑ i, (V i : ℂ) • siteX i

/-- Ising Hamiltonian with diagonal energy `D` and transverse field `V`. -/
def hamiltonian (D : Bits I → ℝ) (V : I → ℝ) : Matrix (Bits I) (Bits I) ℂ :=
  realDiag D + field V

omit [DecidableEq I] in
theorem siteZ_symm (i : I) : (siteZ i).IsSymm := Matrix.diagonal_transpose _

omit [DecidableEq I] in
theorem siteZ_hermitian (i : I) : (siteZ i).IsHermitian := realDiag_hermitian _

theorem siteZ_sq (i : I) : siteZ i * siteZ i = 1 := by
  simp only [siteZ, realDiag, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul, spin_sq,
    Complex.ofReal_one, Matrix.diagonal_one]

theorem siteZ_rows (i : I) : Rows (siteZ i) 1 := by
  intro x
  simp [siteZ, realDiag, Matrix.diagonal_apply, apply_ite norm, Complex.norm_real, abs_spin]

theorem siteX_mul (i : I) (A : Matrix (Bits I) (Bits I) ℂ) (x y : Bits I) :
    (siteX i * A) x y = A (flip i x) y := by
  simp [Matrix.mul_apply, siteX, ite_mul]

theorem mul_siteX (i : I) (A : Matrix (Bits I) (Bits I) ℂ) (x y : Bits I) :
    (A * siteX i) x y = A x (flip i y) := by
  simp [Matrix.mul_apply, siteX, flip_eq_iff, mul_ite]

theorem siteX_symm (i : I) : (siteX i).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  simp only [siteX, Matrix.of_apply, flip_eq_iff i y x, eq_comm (a := y)]

theorem siteX_hermitian (i : I) : (siteX i).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  rw [(siteX_symm i).apply x y]
  simp [siteX, apply_ite star]

theorem siteX_sq (i : I) : siteX i * siteX i = 1 := by
  ext x y
  rw [siteX_mul]
  simp [siteX, Matrix.one_apply]

theorem field_symm (V : I → ℝ) : (field V).IsSymm := by
  simp only [Matrix.IsSymm, field, Matrix.transpose_sum, Matrix.transpose_smul,
    (siteX_symm _).eq]

theorem field_hermitian (V : I → ℝ) : (field V).IsHermitian := by
  change star (field V) = _
  rw [field, star_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((siteX_hermitian i).smul (k := (V i : ℂ)) (by simp [IsSelfAdjoint])).eq

theorem hamiltonian_hermitian (D : Bits I → ℝ) (V : I → ℝ) :
    (hamiltonian D V).IsHermitian := (realDiag_hermitian D).add (field_hermitian V)

end Ising
end Mbl.Memory
