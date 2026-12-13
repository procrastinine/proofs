module

public import Quench.Potts.RowLine
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The norm bound on a physical eigenline

Use the Euclidean operator norm. The amplitude chosen to read an
eigenvalue need not be large.
-/

@[expose] public section
noncomputable section

open Matrix
namespace Quench.Potts.RowLine

open scoped Matrix.Norms.L2Operator

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J} (L : RowLine C s)

theorem norm_value_le {M : Matrix (J → C) (J → C) ℂ} {z : ℂ}
    (h : M *ᵥ L.v = z • L.v) : ‖z‖ ≤ ‖M‖ := by
  let e := (EuclideanSpace.equiv (J → C) ℂ).symm
  have hn : e L.v ≠ 0 := by simpa only [ne_eq, map_eq_zero_iff _ e.injective] using L.ne
  have he := Matrix.l2_opNorm_mulVec M (e L.v)
  change ‖e (M *ᵥ L.v)‖ ≤ ‖M‖ * ‖e L.v‖ at he
  rw [h, map_smul, norm_smul] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hn)

theorem norm_transfer_le (r : ℂ) :
    ‖L.value (transfer C s r)‖ ≤ ‖transfer C s r‖ :=
  L.norm_value_le (L.transfer_eigen r)

theorem norm_homogeneous_le (a d : ℂ) :
    ‖L.value (homogeneous C s a d)‖ ≤ ‖homogeneous C s a d‖ :=
  L.norm_value_le (L.homogeneous_eigen a d)

end Quench.Potts.RowLine
end
