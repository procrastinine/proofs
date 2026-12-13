module

public import Squeezing.HybridCasimir
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Quadratic spin Hamiltonians on a weighted graph

Each of the three spin components has its own real symmetric matrix
of couplings. The definition includes diagonal terms, where a spin
component squared contributes one quarter of the identity. The cost
of a graph measures the sum of squared matrix entries, with a separate
charge for the absolute diagonal.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

variable {N : ℕ}

def site (A : Single) (i : Fin N) : Op N := (1/2:ℂ) • localOp A i

def component (A : Single) (T : Mat N) : Op N :=
  ∑ i, ∑ j, (T i j:ℂ) • (site A i * site A j)

def V (x y z : Mat N) : Op N := component X x + component Y y + component Z z

def frob (T : Mat N) : ℝ := ∑ i, ∑ j, (T i j)^2

def diag (T : Mat N) : ℝ := ∑ i, |T i i|

def cost (x y z : Mat N) := 1 + (frob x + diag x) + (frob y + diag y) + (frob z + diag z)

structure Upper (T : Mat N) (b : ℝ) : Prop where
  symm : T.IsSymm
  center : ∀ i, ∑ j, T i j = 0
  bound : (b • (1 : Mat N) - T).PosSemidef

def Bounded (T : Mat N) (b : ℝ) := Upper T b ∧ Upper (-T) b

def deficit (N : ℕ) : Op N :=
  (((N:ℝ)/2 * ((N:ℝ)/2+1) / N:ℝ):ℂ) • 1 - (((N:ℝ)⁻¹:ℝ):ℂ) • casimir N

theorem frob_nonneg (T : Mat N) : 0 ≤ frob T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem diag_nonneg (T : Mat N) : 0 ≤ diag T :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cost_one (x y z : Mat N) : 1 ≤ cost x y z := by
  unfold cost
  linarith only [frob_nonneg x,frob_nonneg y,frob_nonneg z,
    diag_nonneg x,diag_nonneg y,diag_nonneg z]

theorem cost_pos (x y z : Mat N) : 0 < cost x y z := one_pos.trans_le (cost_one x y z)

end Squeezing.GraphEnergy
