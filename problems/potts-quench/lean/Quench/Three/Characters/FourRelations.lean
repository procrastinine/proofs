module

public import Quench.Three.Characters.FourProjectors

/-!
# From the modular relations to the block identities

The argument takes place in an arbitrary unital algebra, without
assuming finite dimension or semisimplicity.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

open Polynomial

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {R : Phases K} {S T : A}

structure Relations (R : Phases K) (S T : A) : Prop where
  square : S^2 = 1
  cube : (S*T)^3 = 1
  quartic : aeval T R.polynomial = 0

namespace Relations

variable (h : Relations R S T)

include h

theorem involution : S*S = 1 := by rw [← sq,h.square]

theorem inverse_word : S*T*S*T*S = R.inverse T := by
  have he := h.cube
  rw [pow_succ,sq,← mul_assoc,← mul_assoc] at he
  calc
    _ = (S*T*S*T*S*T)*R.inverse T := by
      rw [mul_assoc (S*T*S*T*S),R.inverse_right h.quartic,mul_one]
    _ = _ := by rw [he,one_mul]

theorem backward : S*R.inverse T*S = T*S*T := by
  rw [← h.inverse_word]
  simp only [← mul_assoc,h.involution,one_mul]
  rw [mul_assoc (T*S*T),h.involution,mul_one]

theorem forward : S*T*S = R.inverse T*S*R.inverse T := by
  calc
    _ = (S*T*S*T*S)*S*R.inverse T := by
      rw [mul_assoc (S*T*S*T),h.involution,mul_one,mul_assoc (S*T*S),R.inverse_right h.quartic,mul_one]
    _ = _ := by rw [h.inverse_word]

omit h in
def block (R : Phases K) (S T : A) (i j : Index) := R.projector T i*S*R.projector T j

theorem block_sum {w : Index → K} {U : A} (i j : Index)
    (hw : ∀ a, U * R.projector T a = w a • R.projector T a) :
    ∑ a, w a • (block R S T i a * block R S T a j) =
      R.projector T i * (S*U*S) * R.projector T j := by
  calc
    _ = ∑ a, (R.projector T i*S*U)*R.projector T a*(S*R.projector T j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc (R.projector T i*S),hw,mul_smul_comm,smul_mul_assoc]
      unfold block
      rw [mul_assoc (R.projector T a),← mul_assoc (R.projector T i*S*R.projector T a),
        mul_assoc (R.projector T i*S),R.projector_idem h.quartic]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum, R.projector_sum,mul_one]
      simp only [mul_assoc]

theorem block_square (i j : Index) :
    ∑ a, block R S T i a * block R S T a j = if i=j then R.projector T i else 0 := by
  have he := h.block_sum (w := fun _ => 1) (U := 1) i j (fun _ => by simp)
  simp only [one_smul,mul_one,h.involution] at he
  rw [he]
  split
  · next hij => subst j; exact R.projector_idem h.quartic i
  next hij => exact R.projector_orthogonal h.quartic hij

theorem block_forward (i j : Index) :
    ∑ a, R.z a • (block R S T i a * block R S T a j) =
      ((R.z i)⁻¹ * (R.z j)⁻¹) • block R S T i j := by
  rw [h.block_sum i j (R.projector_left h.quartic),h.forward,← mul_assoc,← mul_assoc,
    R.projector_inverse h.quartic,mul_assoc _ (R.inverse T),R.inverse_projector h.quartic,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,block]

theorem block_backward (i j : Index) :
    ∑ a, (R.z a)⁻¹ • (block R S T i a * block R S T a j) =
      (R.z i * R.z j) • block R S T i j := by
  rw [h.block_sum i j (R.inverse_projector h.quartic),h.backward,← mul_assoc,← mul_assoc,
    R.projector_right h.quartic,mul_assoc _ T,R.projector_left h.quartic,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,block]

def blocks (h : Relations R S T) : Blocks R A where
  P := R.projector T
  B := block R S T
  idem := R.projector_idem h.quartic
  left i j := by simp only [block,← mul_assoc,R.projector_idem h.quartic]
  right i j := by simp only [block,mul_assoc,R.projector_idem h.quartic]
  square := h.block_square
  forward := h.block_forward
  backward := h.block_backward

end Relations

end Quench.Potts.FourPhase
end
