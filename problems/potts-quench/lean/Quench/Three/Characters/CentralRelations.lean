module

public import Quench.Three.Characters.CentralAnnihilator

/-!
# Annihilating translation in the four-phase representation

The spectral projectors come from the phase polynomial of the
translation. The other relations required for the polynomial
identity follow from the involution and the central cube.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

open Polynomial

variable {K R A : Type*} [Field K] [CommRing R] [Ring A] [Algebra K A]
  [Algebra R A] {Q : Phases K} {Z : R} {S T : A}

local notation "σ" => algebraMap K R

structure Relations (Q : Phases K) (Z : R) (S T : A) : Prop where
  square : S^2 = 1
  cube : (S*T)^3 = Z • (1:A)
  quartic : aeval T Q.polynomial = 0

namespace Relations

variable (h : Relations Q Z S T)

include h

theorem involution : S*S = 1 := by rw [← sq,h.square]

theorem inverse_word : S*T*S*T*S = Z • Q.inverse T := by
  have he := h.cube
  rw [pow_succ,sq,← mul_assoc,← mul_assoc] at he
  calc
    _ = (S*T*S*T*S*T)*Q.inverse T := by
      rw [mul_assoc (S*T*S*T*S),Q.inverse_right h.quartic,mul_one]
    _ = _ := by rw [he,smul_mul_assoc,one_mul]

theorem backward : Z • (S*Q.inverse T*S) = T*S*T := by
  rw [← smul_mul_assoc,← mul_smul_comm,← h.inverse_word]
  simp only [← mul_assoc,h.involution,one_mul]
  rw [mul_assoc (T*S*T),h.involution,mul_one]

theorem forward : S*T*S = Z • (Q.inverse T*S*Q.inverse T) := by
  calc
    _ = (S*T*S*T*S)*S*Q.inverse T := by
      rw [mul_assoc (S*T*S*T),h.involution,mul_one,mul_assoc (S*T*S),
        Q.inverse_right h.quartic,mul_one]
    _ = _ := by rw [h.inverse_word,smul_mul_assoc,smul_mul_assoc]

open FourPhase.Relations (block)

variable [Algebra K R] [IsScalarTower K R A]

theorem block_sum {w : Index → K} {U : A} (i j : Index)
    (hw : ∀ a, U * Q.projector T a = w a • Q.projector T a) :
    ∑ a, σ (w a) • (block Q S T i a * block Q S T a j) =
      Q.projector T i * (S*U*S) * Q.projector T j := by
  calc
    _ = ∑ a, (Q.projector T i*S*U)*Q.projector T a*(S*Q.projector T j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [IsScalarTower.algebraMap_smul,mul_assoc (Q.projector T i*S),hw,
        mul_smul_comm,smul_mul_assoc]
      unfold block
      rw [mul_assoc (Q.projector T a),← mul_assoc (Q.projector T i*S*Q.projector T a),
        mul_assoc (Q.projector T i*S),Q.projector_idem h.quartic]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum, Q.projector_sum,mul_one]
      simp only [mul_assoc]

theorem block_square (i j : Index) :
    ∑ a, block Q S T i a * block Q S T a j = if i=j then Q.projector T i else 0 := by
  have he := h.block_sum (w := fun _ => 1) (U := 1) i j (fun _ => by simp)
  simp only [map_one,one_smul,mul_one,h.involution] at he
  rw [he]
  split
  · next hij => subst j; exact Q.projector_idem h.quartic i
  next hij => exact Q.projector_orthogonal h.quartic hij

theorem block_forward (i j : Index) :
    ∑ a, σ (Q.z a) • (block Q S T i a * block Q S T a j) =
      (Z * σ ((Q.z i)⁻¹ * (Q.z j)⁻¹)) • block Q S T i j := by
  rw [h.block_sum i j (Q.projector_left h.quartic),h.forward,
    mul_smul_comm,smul_mul_assoc,mul_smul,IsScalarTower.algebraMap_smul,
    ← mul_assoc,← mul_assoc,Q.projector_inverse h.quartic,
    mul_assoc _ (Q.inverse T),Q.inverse_projector h.quartic,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,block]

theorem block_backward (i j : Index) :
    Z • (∑ a, σ ((Q.z a)⁻¹) • (block Q S T i a * block Q S T a j)) =
      σ (Q.z i * Q.z j) • block Q S T i j := by
  rw [h.block_sum i j (Q.inverse_projector h.quartic),← smul_mul_assoc,
    ← mul_smul_comm,h.backward,IsScalarTower.algebraMap_smul,← mul_assoc,← mul_assoc,
    Q.projector_right h.quartic,mul_assoc _ T,Q.projector_left h.quartic,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,block]

def blocks (h : Relations Q Z S T) : Blocks Q Z A where
  P := Q.projector T
  B := block Q S T
  left i j := by simp only [block,← mul_assoc,Q.projector_idem h.quartic]
  right i j := by simp only [block,mul_assoc,Q.projector_idem h.quartic]
  square := h.block_square
  forward := h.block_forward
  backward := h.block_backward

theorem annihilate [Infinite K] (i : Index) : kill Q Z i • Q.projector T i = 0 :=
  h.blocks.annihilate i

end Relations

end Quench.Potts.FourPhase.Central
