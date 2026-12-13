module

public import Quench.Three.Characters.FourDiagonal

/-!
# Matrix units from the modular blocks

Once the diagonal blocks are known, each weighted identity determines
a single remaining product. Normalizing the blocks by the entries
of the scalar model gives the usual matrix-unit multiplication.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {R : Phases K} {i j k l : Index}

namespace Blocks

variable (D : Blocks R A) (M : Model R)

def unit (i j : Index) := (M.B i j)⁻¹ • D.B i j

theorem unit_block (i j : Index) : M.B i j • D.unit M i j = D.B i j :=
  smul_inv_smul₀ (M.nonzero _ _) _

theorem unit_diag (i : Index) : D.unit M i i = D.P i := by
  rw [unit,D.diagonal M,inv_smul_smul₀ (M.nonzero _ _)]

theorem diag_mul (i k : Index) :
    D.B i i * D.B i k = (M.B i i * M.B i k) • D.unit M i k := by
  rw [D.diagonal M i,smul_mul_assoc,D.left,mul_smul,D.unit_block]

theorem block_mul (i j k : Index) :
    D.B i j * D.B j k = (M.B i j * M.B j k) • D.unit M i k := by
  by_cases h : i = j
  · subst j
    exact D.diag_mul M i k
  obtain ⟨l,m,hh⟩ := complete_pair i j h
  have hn := R.mask_ne hh.2.2.2.1 hh.2.2.2.2.1
  have he := D.filtered hh i k
  rw [D.diag_mul M i k] at he
  have hm := M.toBlocks.filtered hh i k
  have hu := congrArg (fun z : K => z • D.unit M i k) hm
  have hd : (if i = k then M.P i else 0) • D.unit M i k =
      if i = k then D.P i else 0 := by
    split
    · next h => subst k; rw [M.unit,one_smul,D.unit_diag]
    rw [zero_smul]
  simp only [smul_eq_mul,add_smul,sub_smul] at hu
  rw [mul_smul,mul_smul (R.mask l m j),mul_smul (R.coefficient l m i k),
    D.unit_block,mul_smul (R.z l+R.z m),hd] at hu
  exact scalar_cancel hn (add_left_cancel (he.trans hu.symm))

theorem unit_mul (i j k : Index) :
    D.unit M i j * D.unit M j k = D.unit M i k := by
  rw [unit,unit,smul_mul_assoc,mul_smul_comm,D.block_mul M i j k,
    smul_smul,← mul_inv,inv_smul_smul₀ (mul_ne_zero (M.nonzero _ _) (M.nonzero _ _))]

theorem unit_left (i j : Index) : D.P i * D.unit M i j = D.unit M i j := by
  rw [← D.unit_diag M i,D.unit_mul]

theorem unit_right (i j : Index) : D.unit M i j * D.P j = D.unit M i j := by
  rw [← D.unit_diag M j,D.unit_mul]

theorem unit_zero (h : D.P j * D.P k = 0) (i l : Index) :
    D.unit M i j * D.unit M k l = 0 := by
  rw [← D.unit_right M i j,← D.unit_left M k l,mul_assoc,← mul_assoc (D.P j),
    h,zero_mul,mul_zero]

end Blocks

end Quench.Potts.FourPhase
end
