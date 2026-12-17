import Kpz.ThermalCurrent.SpinLoss
import Kpz.ThermalState.MarkPairing
import Kpz.ThermalState.MarginalSpin

/-!
# Spin scattering through independent intervals

Matrix blocks over the register indices reduce partial expectations
to scalar products of expectations on the two physical intervals.
The resulting order of composition is the order for observables.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable {m : ℕ} [NeZero d] (P : Obs d n) (D : Obs d m)

theorem contract_front (X : Joint α d n) (hD : ntr D = 1) :
    contract (tensor P D) (pad (n+m) 0 X) = contract P X := by
  ext a b
  rw [contract_apply, contract_apply, block_pad]
  exact tensor_front _ _ _ hD

theorem contract_back (Y : Joint α d m) (hP : ntr P = 1) :
    contract (tensor P D) (pad (n+m) n Y) = contract D Y := by
  ext a b
  rw [contract_apply, contract_apply, block_pad]
  exact tensor_back _ _ _ hP

theorem contract_parts (X : Joint α d n) (Y : Joint α d m) (Z : Joint α d n) :
    contract (tensor P D) (pad (n+m) 0 X * pad (n+m) n Y * pad (n+m) 0 Z) =
      contract P (X * auxHom α _ (contract D Y) * Z) := by
  ext a b
  simp only [contract_apply, block_mul, block_pad, Finset.sum_mul, Finset.mul_sum, ntr_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ntr (tensor P D *
      (front n m (block a j X) * back n m (block j i Y) * front n m (block i b Z))) =
    ntr (P * (block a j X * block j i (auxHom α _ (contract D Y)) * block i b Z))
  rw [Matrix.mul_assoc, (commute_parts (block i b Z) (block j i Y)).symm.eq,
    ← Matrix.mul_assoc (front n m _), ← front_mul, tensor_front_back, block_aux, contract_apply,
    mul_smul_comm, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, ntr_smul, mul_comm]

theorem contract_marginal {o : ℕ} (X : Joint α d m) :
    contract P (pad n o X) = contract (marginal o m P) X := by
  ext a b
  rw [contract_apply, contract_apply, block_pad, marginal_eval]

variable [Nonempty α] (R : Gate α d)

theorem contract_extend (Y : Joint α d m) :
    contract (tensor P D) (extendLeft R (n+m) n Y) =
      contract P (registerSweep R (contract D Y) n) := by
  rw [extendLeft_eq, ← pad_prefix R (by omega : n ≤ n+m), ← pad_star,
    contract_parts]
  rfl

theorem contract_compose (Q : Matrix α α ℂ) :
    contract (tensor P D) (registerSweep R Q (n+m)) =
      contract P (registerSweep R (contract D (registerSweep R Q m)) n) := by
  rw [← contract_extend, registerSweep, registerSweep, extendLeft_full R _ le_rfl,
    pad_aux, R.Uk_eq_Ug]

theorem contract_factor {Q : Matrix α α ℂ} {z : ℂ}
    (h : contract D (registerSweep R Q m) = z • Q) :
    contract (tensor P D) (registerSweep R Q (n+m)) =
      z • contract P (registerSweep R Q n) := by
  rw [contract_compose, h]
  simp only [registerSweep, map_smul, mul_smul_comm, smul_mul_assoc]

variable {R D}

theorem Rotates.multiplicative (h : Rotates R A V) (S : LaxData.Sectors A.T)
    (ha : A.cT ≠ 0) (hp : SpinInvariant V D) {v : Fin N → ℝ}
    (hv : ntr (A.act v * A.act v) ≠ 0) :
    transmission R (A.act v) (n+m) (tensor P D) =
      transmission R (A.act v) n P * transmission R (A.act v) m D := by
  have h' := contract_factor P D R (h.transmit S ha hp hv)
  let Q := A.act v
  suffices h₁ : ntr (Q * contract (tensor P D) (registerSweep R Q (n+m))) / ntr (Q * Q) =
      ntr (Q * contract P (registerSweep R Q n)) / ntr (Q * Q) *
        transmission R (A.act v) m D from h₁
  unfold Q
  rw [h', mul_smul_comm, ntr_smul]
  ring

end Kpz.ThermalCurrent
