module

public import Mbl.Grain.Filter
public import Mbl.Memory.Sign

/-!
# A Hamiltonian that preserves the trial sign

Averaging the Hamiltonian with its conjugate by an involution removes
just the terms that change the sign. The operator norm cost is exactly
half the commutator norm.
-/

@[expose] public section
noncomputable section

namespace Mbl.Barrier

open Matrix Mbl.Memory Mbl.Grain
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Q T U : Matrix ι ι ℂ} {E : ι → ℝ} {w : ℝ} {x : ι → ℂ}

def preserving (H Q : Matrix ι ι ℂ) := ((2:ℂ)⁻¹) • (H + Q * H * Q)

omit [DecidableEq ι] in
theorem preserving_hermitian (hh : H.IsHermitian) (hq : Q.IsHermitian) :
    (preserving H Q).IsHermitian := by
  rw [preserving]
  have ht : (Q*H*Q).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hq.eq, hh.eq, Matrix.mul_assoc]
  exact (hh.add ht).smul (by simp [IsSelfAdjoint])

theorem preserving_commute (H : Matrix ι ι ℂ) (hq : Q * Q = 1) :
    Commute (preserving H Q) Q := by
  unfold Commute SemiconjBy preserving
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.mul_assoc (Q*H) Q Q, hq,
    mul_one, ← Matrix.mul_assoc Q (Q*H), ← Matrix.mul_assoc Q Q, hq, one_mul, add_comm]

theorem preserving_cost (H : Matrix ι ι ℂ) (hq : Q * Q = 1) (hh : Q.IsHermitian) :
    ‖H - preserving H Q‖ = ‖H * Q - Q * H‖ / 2 := by
  have he : H - preserving H Q = ((2:ℂ)⁻¹) • ((H*Q-Q*H)*Q) := by
    rw [sub_mul, Matrix.mul_assoc H, hq, mul_one, preserving, sub_eq_iff_eq_add, ← smul_add]
    rw [show (H-Q*H*Q)+(H+Q*H*Q) = H+H by abel, ← two_smul ℂ H, inv_smul_smul₀ (by norm_num)]
  rw [he, norm_smul, norm_inv, CStarRing.norm_mul_mem_unitary _ (unitary_of_sign hh hq)]
  norm_num
  ring

end Mbl.Barrier
