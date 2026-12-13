module

public import Quench.Three.Characters.FourPhases
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# The inversion matrix in a basis of translation phases

For projections onto the four eigenspaces of T, the blocks of S
obey the three identities given by squaring S and conjugating T and
its inverse. Applying the separating polynomial in the middle index
leaves just two terms.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

structure Blocks (R : Phases K) (A : Type*) [Ring A] [Algebra K A] where
  P : Index → A
  B : Index → Index → A
  idem : ∀ i, P i * P i = P i
  left : ∀ i j, P i * B i j = B i j
  right : ∀ i j, B i j * P j = B i j
  square : ∀ i j, ∑ a, B i a * B a j = if i = j then P i else 0
  forward : ∀ i j, ∑ a, R.z a • (B i a * B a j) =
    ((R.z i)⁻¹ * (R.z j)⁻¹) • B i j
  backward : ∀ i j, ∑ a, (R.z a)⁻¹ • (B i a * B a j) =
    (R.z i * R.z j) • B i j

namespace Blocks

variable {R : Phases K} (D : Blocks R A) {i j k l : Index}

theorem weighted (k l i j : Index) :
    ∑ a, R.mask k l a • (D.B i a * D.B a j) =
      R.coefficient k l i j • D.B i j -
        (R.z k+R.z l) • (if i = j then D.P i else 0) := by
  simp only [Phases.mask,add_smul,sub_smul,mul_smul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.smul_sum,D.square,D.forward,D.backward]
  unfold Phases.coefficient
  module

theorem filtered (h : Four i j k l) (a b : Index) :
    R.mask k l i • (D.B a i * D.B i b) + R.mask k l j • (D.B a j * D.B j b) =
      R.coefficient k l a b • D.B a b -
        (R.z k+R.z l) • (if a = b then D.P a else 0) := by
  rw [← D.weighted,h.sum,(R.mask_zero k l).1,(R.mask_zero k l).2,
    zero_smul,zero_smul,add_zero,add_zero]

theorem corner (h : Four i j k l) :
    Corner (R.coefficient k l i j) (R.mask k l i * -R.mask k l j)
      (R.coefficient k l i i) (R.mask k l i * (R.z k+R.z l))
      (-R.coefficient k l j j) (R.mask k l j * (R.z k+R.z l))
      (R.mask k l i • D.B i i) (D.B i j) (D.B j i) (-R.mask k l j • D.B j j)
      (D.P i) (D.P j) := by
  refine ⟨D.left _ _,D.right _ _,?_,?_,?_⟩
  · have he := D.filtered h i j
    rw [ite_eq_right h.1,smul_zero,sub_zero] at he
    rw [smul_mul_assoc,mul_smul_comm]
    linear_combination (norm := module) he
  · have he := D.filtered h i i
    rw [ite_eq_left rfl] at he
    rw [smul_mul_assoc,mul_smul_comm]
    linear_combination (norm := module) -(R.mask k l i) • he
  have he := D.filtered h j j
  rw [ite_eq_left rfl] at he
  rw [smul_mul_assoc,mul_smul_comm]
  linear_combination (norm := module) -(R.mask k l j) • he

end Blocks

end Quench.Potts.FourPhase
end
