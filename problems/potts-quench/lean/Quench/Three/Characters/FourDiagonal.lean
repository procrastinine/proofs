module

public import Quench.Three.Characters.FourBlocks

/-!
# Determination of the diagonal blocks

A scalar model with no zero entries fixes how each diagonal block
acts on all off-diagonal blocks. The defect annihilates them. The
involution and inversion relations would then force a sixth root
of unity on any nonzero defect.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {R : Phases K} {i j k l : Index}

structure Model (R : Phases K) extends Blocks R K where
  unit : ∀ i, P i = 1
  nonzero : ∀ i j, B i j ≠ 0

namespace Blocks

variable (D : Blocks R A) (M : Model R)

theorem diag_on (h : i ≠ j) : D.B i i * D.B i j = M.B i i • D.B i j := by
  obtain ⟨k,l,hk⟩ := complete_pair i j h
  have h₀ := M.toBlocks.corner hk
  rw [M.unit,M.unit] at h₀
  have hv := ((D.corner hk).compare h₀ (M.nonzero i j) (R.coefficient_ne hk)).2
  rw [smul_mul_assoc,smul_eq_mul, mul_smul] at hv
  exact scalar_cancel (R.mask_ne hk.2.1 hk.2.2.1) hv

theorem offdiag_annihilator {E : A} (h : ∀ j, i ≠ j → E * D.B i j = 0)
    (w : Index → K) :
    E * (∑ j, w j • (D.B i j * D.B j i)) = w i • (E * (D.B i i * D.B i i)) := by
  rw [Finset.mul_sum,Finset.sum_eq_single i,mul_smul_comm]
  · intro j _ hj
    rw [mul_smul_comm,← mul_assoc,h j hj.symm,zero_mul,smul_zero]
  simp

theorem diagonal (i : Index) : D.B i i = M.B i i • D.P i := by
  let E := D.B i i - M.B i i • D.P i
  have hp : E * D.P i = E := by
    unfold E
    rw [sub_mul,smul_mul_assoc,D.idem,D.right]
  have he (j : Index) (hj : i ≠ j) : E * D.B i j = 0 := by
    unfold E
    rw [sub_mul,smul_mul_assoc,D.left,D.diag_on M hj,sub_self]
  have h₁ := D.offdiag_annihilator he (fun _ => 1)
  simp only [one_smul,D.square,ite_true,hp] at h₁
  have h₂ := D.offdiag_annihilator he R.z
  rw [D.forward,mul_smul_comm] at h₂
  exact sub_eq_zero.mp (diagonal_fixed (R.ne i) (R.sixth i) h₁.symm h₂.symm)

end Blocks

end Quench.Potts.FourPhase
end
