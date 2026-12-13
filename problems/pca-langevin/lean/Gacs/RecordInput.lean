import Gacs.OperatorCircuit
import Gacs.ConditionalGate

/-!
# From a quantum conditional estimate to the input of the next stage

Compute projected norms from the effects of the readout, allowing
several final basis indices for each coarse error label. The new
input vector is the unmeasured purification on that record branch.
-/

open Finset Real Gacs.Hybrid
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gacs.LocalWeights.Tilt

variable {I J X R Ω ι : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype R] [Fintype Ω] [DecidableEq X] [DecidableEq ι]
  {P : Footprints ι X} {N : R → Matrix I I ℂ}
  {bad : R → Finset X} {z : ℝ} (T : Tilt P N bad z)
  (B : Matrix I J ℂ) (v : Ket Ω) (label : Ω → R)

omit [Fintype R] [DecidableEq I] [DecidableEq X] [DecidableEq ι] in
theorem project (A : Set Ω) :
    ‖select A v‖ ^ 2 = ∑ a, A.indicator (fun i => ‖v i‖ ^ 2) a := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun a _ => by
    by_cases h : a ∈ A <;> simp [Set.indicator,select_apply,h]

variable [DecidableEq R]
  (hw : ∀ r, weight B (N r) = ∑ a ∈ univ.filter (fun a => label a = r), ‖v a‖ ^ 2)

include T hw in
theorem input_bound (D : Finset X) :
    ‖select {a | D ⊆ bad (label a)} v‖ ^ 2 ≤ (exp (4 * P.δ) / z)^D.card * ‖v‖ ^ 2 := by
  have h := T.conditioned B D
  simp only [hw] at h
  rw [sum_fiberwise _ label] at h
  rw [project,PiLp.norm_sq_eq_of_L2]
  refine le_trans (le_of_eq ?_) h
  rw [← sum_fiberwise _ label,sum_filter (s := (univ : Finset R))]
  refine sum_congr rfl ?_
  intro r _
  by_cases hr : D ⊆ bad r
  · rw [ite_eq_left hr]
    exact sum_congr rfl fun a ha => Set.indicator_of_mem
      (show a ∈ {i | D ⊆ bad (label i)} by simpa [(mem_filter.mp ha).2]) _
  · rw [ite_eq_right hr]
    exact sum_eq_zero fun a ha => Set.indicator_of_notMem
      (show a ∉ {i | D ⊆ bad (label i)} by simpa [(mem_filter.mp ha).2]) _

/-- The only input hypothesis used by `Circuit.from_record`. -/
def input : Input X Ω where
  bad a := bad (label a)
  v := v
  cost _ := (√(exp (4*P.δ)/z)).toNNReal
  bound D := by
    have h := T.input_bound B v label hw D
    apply NNReal.coe_le_coe.mp
    simp only [prod_const,NNReal.coe_mul,NNReal.coe_pow,coe_nnNorm,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have hz := T.pos
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,mul_comm D.card, pow_mul,Real.sq_sqrt (by positivity),mul_comm]
    exact h

end Gacs.LocalWeights.Tilt
