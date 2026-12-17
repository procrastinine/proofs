import Kpz.ThermalCurrent.Compose
import Kpz.ThermalState.BlockRecurrence
import Kpz.Rows.ChargeRow

/-!
# Physical inputs to the scalar renewal equation

The single site has the tracial state. On longer intervals we use
invariance and the exact variance identity, without a tracial assumption.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

omit [Nonempty α] in
theorem contract_vertex (i : Fin n) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    contract (1 : Obs d n) (thA i X) = ptrS X := by
  ext a b
  rw [contract_apply, Matrix.one_mul]
  exact ntr_loc i (block a b X)

omit [Nonempty α] in
theorem transmission_single (η : Bond d) (β : ℝ) {q : One d} {z : ℂ}
    (hc : R.ChargeGate Q q z) (hv : ntr (Q * Q) ≠ 0) :
    transmission R Q 1 (state η β 0) = z := by
  apply transmission_eq hv
  rw [state_singleton, registerSweep, R.Ug_one, Gate.Rg, ← thA_conjTranspose,
    ← thA_aux (0 : Fin 1) Q, ← map_mul, ← map_mul, contract_vertex]
  exact hc.contract

/-- Physical spin, register and invariant bond for one sweep. -/
structure SpinInput (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ)
    (A : Rep G α) (R : Gate α d) where
  h : Two d
  bond : η.h = toCfg h
  inv : Invariant V h
  rot : Rotates R A V
  sec : LaxData.Sectors A.T
  coef : 0 < A.cT
  dir : v ≠ 0

def through (η : Bond d) (β : ℝ) (R : Gate α d) (Q : Matrix α α ℂ) (j : ℕ) :=
  transmission R Q (j+1) (state η β j)

def piece (η : Bond d) (β : ℝ) (R : Gate α d) (Q : Matrix α α ℂ) (j k : ℕ) :=
  transmission R Q k (marginal 0 k (state η β j))

def tailSpin (η : Bond d) (β : ℝ) (R : Gate α d) (Q : Matrix α α ℂ) :=
  output η β (transmission R Q)

namespace SpinInput

variable (B : SpinInput η V v A R)

def variance (A : Rep G α) (v : Fin N → ℝ) := A.cT * ∑ b, v b ^ 2

include B

omit [Nonempty α] in
theorem positive : 0 < variance A v := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp B.dir
  exact mul_pos B.coef (Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨b,Finset.mem_univ b,sq_pos_of_ne_zero hb⟩)

omit [Nonempty α] in
theorem nonzero : ntr (A.act v * A.act v) ≠ 0 := by
  rw [LaxChain.ntr_act_mul_act]
  exact Complex.ofReal_ne_zero.mpr B.positive.ne'

theorem bound (l : ℕ) (ρ : Obs d l) (hp : 0 ≤ ρ) (hn : ntr ρ = 1)
    (hi : SpinInvariant V ρ) : ‖transmission R (A.act v) l ρ‖ ≤ 1 :=
  (B.rot.loss B.sec B.coef.ne' hi hp hn B.positive (LaxChain.ntr_act_mul_act _ _)).1

theorem defect (l : ℕ) (ρ : Obs d l) (hp : 0 ≤ ρ) (hn : ntr ρ = 1)
    (hi : SpinInvariant V ρ) :
    2 * variance A v * ‖1 - transmission R (A.act v) l ρ‖ ≤
      (l * vertexCost R (A.act v))^2 :=
  (B.rot.loss B.sec B.coef.ne' hi hp hn B.positive (LaxChain.ntr_act_mul_act _ _)).2.2

theorem through_bound (β : ℝ) (j : ℕ) : ‖through η β R (A.act v) j‖ ≤ 1 :=
  B.bound _ _ (state_positive η β j) (state_normalized η β j)
    (interval_invariant B.bond B.inv β j)

theorem piece_bound (β : ℝ) (j k : ℕ) (hk : k ≤ j) :
    ‖piece η β R (A.act v) j k‖ ≤ 1 :=
  B.bound _ _ (marginal_nonnegative (state_positive η β j) (by omega))
    (marginal_normalized (state_normalized η β j) (by omega))
    (interval_marginal_invariant B.bond B.inv β (by omega))

theorem through_loss (β : ℝ) (j : ℕ) :
    2 * variance A v * ‖1 - through η β R (A.act v) j‖ ≤
      ((j+1:ℝ) * vertexCost R (A.act v))^2 := by
  simpa only [through, Nat.cast_add, Nat.cast_one] using
    B.defect _ _ (state_positive η β j) (state_normalized η β j)
      (interval_invariant B.bond B.inv β j)

theorem piece_loss (β : ℝ) (j k : ℕ) (hk : k ≤ j) :
    2 * variance A v * ‖1 - piece η β R (A.act v) j k‖ ≤
      (k * vertexCost R (A.act v))^2 :=
  B.defect _ _ (marginal_nonnegative (state_positive η β j) (by omega))
    (marginal_normalized (state_normalized η β j) (by omega))
    (interval_marginal_invariant B.bond B.inv β (by omega))

theorem tail_equation (β : ℝ) (S : Scale (Z η β)) (k : ℕ) :
    tailSpin η β R (A.act v) k = (law η β S).source (piece η β R (A.act v)) k +
      ∑ j ∈ Finset.range (k+1), ((law η β S).physicalWeight (k-j):ℂ) *
        through η β R (A.act v) (k-j-1) * tailSpin η β R (A.act v) j :=
  output_recurrence B.bond B.inv β _ S
    (fun _ _ _ _ _ hp => B.rot.multiplicative _ B.sec B.coef.ne' hp B.nonzero)
    (fun _ _ _ => rfl) k

end SpinInput
end Kpz.ThermalCurrent
