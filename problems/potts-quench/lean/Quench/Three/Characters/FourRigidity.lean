module

public import Quench.Three.Characters.FourRelations

/-!
# Rigidity of a modular action with four allowed phases

The matrix units are defined on the original representation. The
formulas show directly that every vector is a sum of components of
columns transforming like the scalar model.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {R : Phases K} {S T : A} {i j k l : Index}

namespace Relations

def E (h : Relations R S T) (M : Model R) := h.blocks.unit M

variable (h : Relations R S T) (M : Model R)

theorem E_diag (i : Index) : h.E M i i = R.projector T i := h.blocks.unit_diag M i

theorem E_sum : ∑ i, h.E M i i = 1 := by simp only [E_diag,Phases.projector_sum]

theorem E_mul (i j k l : Index) :
    h.E M i j * h.E M k l = if j=k then h.E M i l else 0 := by
  split
  · next h' => subst k; exact h.blocks.unit_mul M _ _ _
  next h' => exact h.blocks.unit_zero M (R.projector_orthogonal h.quartic h') _ _

theorem E_left (i j : Index) :
    R.projector T i * h.E M i j = h.E M i j := h.blocks.unit_left M _ _

theorem E_right (i j : Index) :
    h.E M i j * R.projector T j = h.E M i j := h.blocks.unit_right M _ _

theorem E_T (i j : Index) : h.E M i j * T = R.z j • h.E M i j := by
  rw [← h.E_right M i j,mul_assoc,R.projector_right h.quartic,mul_smul_comm]

theorem T_E (i j : Index) : T * h.E M i j = R.z i • h.E M i j := by
  rw [← h.E_left M i j,← mul_assoc,R.projector_left h.quartic,smul_mul_assoc]

theorem E_S (i j : Index) :
    h.E M i j * S = ∑ k, M.B j k • h.E M i k := by
  calc
    _ = ∑ k, h.E M i j * block R S T j k := by
      unfold block
      simp only [← mul_assoc,h.E_right,← Finset.mul_sum, R.projector_sum,mul_one]
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change h.E M i j * h.blocks.B j k = _
      rw [← h.blocks.unit_block M j k,mul_smul_comm]
      exact congrArg (M.B j k • ·) (h.blocks.unit_mul M i j k)

theorem S_E (i j : Index) :
    S * h.E M i j = ∑ k, M.B k i • h.E M k j := by
  calc
    _ = ∑ k, block R S T k i * h.E M i j := by
      unfold block
      simp only [mul_assoc,h.E_left,← Finset.sum_mul,R.projector_sum,one_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change h.blocks.B k i * h.E M i j = _
      rw [← h.blocks.unit_block M k i,smul_mul_assoc]
      exact congrArg (M.B k i • ·) (h.blocks.unit_mul M k i j)

theorem E_ne [Nontrivial A] (i j : Index) : h.E M i j ≠ 0 := by
  intro he
  have hd (k : Index) : h.E M k k = 0 := by
    have hm : h.E M k i * h.E M i j * h.E M j k = h.E M k k := by
      simp only [E_mul,ite_true]
    rw [he,mul_zero,zero_mul] at hm
    exact hm.symm
  exact zero_ne_one ((Finset.sum_eq_zero (fun i _ => hd i)).symm.trans (h.E_sum M))

end Relations

end Quench.Potts.FourPhase
end
