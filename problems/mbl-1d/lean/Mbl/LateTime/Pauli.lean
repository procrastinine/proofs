module

public import Mbl.LateTime.Symmetry
public import Mbl.Memory.Family

/-!
# Imaginary Pauli observables for real Hamiltonians

Pauli Y is skew under transposition in the spin basis. Therefore any
real spin Hamiltonian with distinct unordered pair sums has the same
operator limit for any two Y observables, including at distinct sites.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl

namespace Memory.Ising

variable {I : Type*} [DecidableEq I] [Fintype I]

omit [Fintype I] in
lemma spin_flip (i : I) (x : Bits I) : spin i (flip i x) = -spin i x := by
  cases hx : x i <;> simp [spin, hx]

theorem siteZ_siteX (i : I) : siteZ i * siteX i = -(siteX i * siteZ i) := by
  ext x y
  rw [Matrix.neg_apply, siteZ,realDiag,diagonal_mul,mul_diagonal]
  by_cases h : flip i x = y
  · subst y
    simp [spin_flip,siteX]
  · simp [siteX,h]

theorem siteX_commute (i j : I) : Commute (siteX i) (siteX j) := by
  change siteX i * siteX j = siteX j * siteX i
  ext x y
  rw [siteX_mul, siteX_mul]
  simp [siteX, flip_comm j i]

theorem siteZ_commute_siteX {i j : I} (h : i ≠ j) : Commute (siteZ i) (siteX j) :=
  (siteZ_local (S := {i}) (Finset.mem_singleton_self _) (fun _ => 1)).commX
    (by simp [h.symm]) one_ne_zero

/-- Pauli Y with the convention X Y = i Z. -/
def siteY (i : I) := Complex.I • (siteX i * siteZ i)

theorem siteY_transpose (i : I) : (siteY i)ᵀ = -(siteY i) := by
  rw [siteY, transpose_smul, transpose_mul, (siteZ_symm i).eq,
    (siteX_symm i).eq, siteZ_siteX, smul_neg]

theorem siteY_hermitian (i : I) : (siteY i).IsHermitian := by
  change star (siteY i) = _
  rw [siteY,star_smul,star_mul,(siteZ_hermitian i).star_eq,(siteX_hermitian i).star_eq,
    Complex.star_def,Complex.conj_I,siteZ_siteX,neg_smul,smul_neg,neg_neg]

theorem siteY_sq (i : I) : siteY i * siteY i = 1 := by
  rw [siteY, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    Matrix.mul_assoc, ← Matrix.mul_assoc (siteZ i), siteZ_siteX, Matrix.neg_mul,
    Matrix.mul_assoc (siteX i) (siteZ i), siteZ_sq, mul_one, Matrix.mul_neg,
    siteX_sq, neg_smul, one_smul, neg_neg]

theorem siteX_siteY (i : I) : siteX i * siteY i = Complex.I • siteZ i := by
  rw [siteY, Matrix.mul_smul, ← Matrix.mul_assoc, siteX_sq, one_mul]

end Memory.Ising

namespace LateTime

open Memory Memory.Ising

variable {I : Type*} [DecidableEq I] [Fintype I]
    {H U : Matrix (Bits I) (Bits I) ℂ} {E : Bits I → ℝ}

theorem yy_mean (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U H = realDiag E) (h : Nonresonant E) (hh : H.IsSymm) (i j : I) :
    HasMean (otoc H (siteY i) (siteY j)) 0 ∧
    HasMean (commutatorSquare H (siteY i) (siteY j)) (1 + 1) := by
  have hd (k : I) := skew_diagonal hU hE h.injective hh (siteY_transpose k)
  exact ⟨otoc_zero hU hE h (hd i) (hd j), commutator_two hU hE h
    (siteY_hermitian i) (siteY_sq i) (siteY_hermitian j) (siteY_sq j) (hd i) (hd j)⟩

theorem ising_yy {D : Bits I → ℝ} {V : I → ℝ}
    (hU : U ∈ unitary (Matrix (Bits I) (Bits I) ℂ))
    (hE : coords U (hamiltonian D V) = realDiag E) (h : Nonresonant E) (i j : I) :
    HasMean (otoc (hamiltonian D V) (siteY i) (siteY j)) 0 ∧
    HasMean (commutatorSquare (hamiltonian D V) (siteY i) (siteY j)) (1 + 1) :=
  yy_mean hU hE h (hamiltonian_symm D V) i j

end LateTime

end Mbl
