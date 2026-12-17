import Kpz.ThermalCurrent.VertexQuadraticLast
import Kpz.Experiment.TwistBound

/-!
# The error made at the last renewal

When the entrance perturbation is truncated at the last renewal it
is supported on the earlier spins alone. The final block contracts
against the test independently, with an error bounded uniformly in
the length of this final block.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {V : Fin N → One d}

namespace Quadratic

open Kpz.ThermalRegister

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalTransport Kpz.ThermalRegister.Response

namespace Endpoint

variable {I : Type} {L : I → Mat α} {ε a : ℝ}


variable {R : Gate α d} {T : Fin N → Mat α} {E : Bool → PairM α (Fin d)}
    {n m : ℕ}

variable [Nonempty α]

lemma trace_bound (X : Mat α) : ‖ntr X‖ ≤ ‖X‖ := by
  rw [ntr,mul_comm,← div_eq_mul_inv]
  exact Kpz.Experiment.norm_trace_div_card_le _

lemma evaluate_bound (D X : Mat α) : |evaluate D X| ≤ ‖D‖ * ‖X‖ :=
  (Complex.abs_re_le_norm _).trans ((trace_bound _).trans (norm_mul_le ..))

omit [NeZero d] in
private lemma test_bound {P : Obs d n} (hp : 0 ≤ P) (hn : ntr P = 1)
    (M : Joint α d n) : |(ntr (contract P M)).re| ≤ ‖M‖ :=
  (Complex.abs_re_le_norm _).trans ((trace_bound _).trans (contract_norm hp hn _))

lemma compose (P : Obs d n) (D : Obs d m) (X : Mat α) (U : Joint α d n) :
    contract (tensor P D) (pad (n+m) 0 U * registerSweep R X (n+m)) =
      contract P (U * registerSweep R (contract D (registerSweep R X m)) n) := by
  have he : registerSweep R X (n+m) =
      extendLeft R (n+m) n (registerSweep R X m) := by
    rw [registerSweep,registerSweep,extendLeft_full R _ le_rfl,pad_aux,R.Uk_eq_Ug]
  rw [he,extendLeft_eq,← pad_prefix R (by omega : n ≤ n+m),← pad_star,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← pad_mul _ _ (by omega),contract_parts]
  simp only [registerSweep,Matrix.mul_assoc]

def action (η : Bond d) (β : ℝ) (R : Gate α d) (j : ℕ) (X : Mat α) : Mat α :=
  contract (state η β j) (registerSweep R X (j+1))

namespace Ends
variable (h : Ends η R T V L ε a E)
include h

omit [Nonempty α] in
theorem inserted_value (β : ℝ) (X : Mat α) (hn : 1 ≤ n) :
    (ntr (contract (freeState η β n) (cocycle η β E false n * registerSweep R X n))).re =
      evaluate (density η β E n) X := by
  cases n with
  | zero => omega
  | succ n => rw [evaluate,h.exit]

theorem bounded (β : ℝ) (X : Mat α) (j n : ℕ) :
    |lastValue η β R E X j n| ≤ 2 * price η (-β) a * ‖X‖ := by
  have hp := tensor_nonnegative (freeState_nonnegative η β n) (state_positive η β j)
  have hn : ntr (tensor (freeState η β n) (state η β j)) = 1 := by
    rw [tensor_ntr,freeState_normalized,state_normalized,mul_one]
  rw [lastValue,inserted,functional_apply]
  refine (test_bound hp hn _).trans ((norm_mul_le ..).trans
    (mul_le_mul ?_ (norm_spin R X _) (norm_nonneg _) (by have := price_pos η (-β) a; positivity)))
  exact (h.local_term (n+j) false).relative_norm η β

theorem last_error (β : ℝ) (X : Mat α) (j n : ℕ) (hn : 1 ≤ n) :
    |lastValue η β R E X j n - evaluate (density η β E n) (action η β R j X)| ≤
      price η (-β) a * (1/2)^(n-1) * ‖X‖ := by
  have hp := tensor_nonnegative (freeState_nonnegative η β n) (state_positive η β j)
  have ht : ntr (tensor (freeState η β n) (state η β j)) = 1 := by
    rw [tensor_ntr,freeState_normalized,state_normalized,mul_one]
  rw [lastValue,inserted,functional_apply,← h.inserted_value _ _ hn,action,
    ← compose,← Complex.sub_re,← ntr_sub,← map_sub,← Matrix.sub_mul]
  exact (test_bound hp ht _).trans ((norm_mul_le ..).trans (mul_le_mul
    (h.approximation β hn (by omega)) (norm_spin _ _ _) (norm_nonneg _)
    (by have := price_pos η (-β) a; positivity)))

end Ends
end Endpoint
end Quadratic
end Kpz.ThermalCurrent
