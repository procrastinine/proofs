import Kpz.Profile.ScatterEndpoint

/-!
# The finite trace comparison for rectangular generators

The algebraic input consists of a Hermitian two-eigenvalue generator
at each label, a common resolution of the identity with the prescribed
first moments, and the unitary RLL interchange at two shifts. All error
bounds are consequences of these identities. The comparison is uniform
in the number of factors and the absolute values of their rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory Kpz.Rows.Gate Kpz.Profile.Interchange
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d ι : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {ν : α → Measure (Plane d)}
  [∀ i, IsProbabilityMeasure (ν i)] {s : α → RowLabel} {N B : ℝ}
  {C : Coherent ι (α → Plane d) (Measure.pi ν)}
  {R : ∀ i, Rectangle ι d N (s i)} {q : Matrix d d ℂ} {L M : List α}
  {T : (α → Plane d) → α → Plane d}

variable (U : α → α → unitaryGroup ι ℂ)

/-- Apply the rightmost label of L to all labels of M first. -/
def blockUnitary (L M : List α) : Matrix ι ι ℂ :=
  ((L.reverse.flatMap fun i => M.map fun j => (U i j).val).reverse).prod

def coupledGate (hν : Invariant ν) (g : Geometry s B N) (i j : α) :
    Interchange ι (α → Plane d) (Measure.pi ν) :=
  if hij : i ≠ j then
    ⟨(U i j).val, mul_eq_one_comm.mp (UnitaryGroup.star_mul_self _),
      step s i j (g.distinct hij), continuous_step _ _ _ _, step_preserving _ _ _ _ ν hν⟩
  else
    ⟨(U i j).val, mul_eq_one_comm.mp (UnitaryGroup.star_mul_self _),
      id, continuous_id, MeasurePreserving.id _⟩

private lemma coupledGate_U (hν : Invariant ν) (g : Geometry s B N) (i j : α) :
    (coupledGate U hν g i j).U = (U i j).val := by
  unfold coupledGate
  split <;> rfl

private lemma coupledGate_T (hν : Invariant ν) (g : Geometry s B N) {i j : α} (hij : i ≠ j) :
    (coupledGate U hν g i j).T = step s i j (g.distinct hij) := by
  simp [coupledGate, hij]

private lemma chain_operators (G : List (Interchange ι (α → Plane d) (Measure.pi ν))) :
    (chain G).U = ((G.map Interchange.U).reverse).prod := by
  induction G with
  | nil => rfl
  | cons J G ih => simp only [chain_U_cons, ih, List.map_cons, List.reverse_cons,
      List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one]

lemma coupled_block (hν : Invariant ν) (g : Geometry s B N) (L M : List α) :
    (chain (block (coupledGate U hν g) L M)).U = blockUnitary U L M := by
  rw [chain_operators]
  simp [block, blockUnitary, List.map_flatMap, Function.comp_def, coupledGate_U]

/-- Constant in the polynomial comparison, depending only on the
one-site dimension and the probe. -/
def costConstant (q : Matrix d d ℂ) :=
  18 * comparisonConstant d ^ 3 * gateConstant q ^ 15

lemma costConstant_one (q : Matrix d d ℂ) : 1 ≤ costConstant q := by
  have h₁ := one_le_pow₀ (comparisonConstant_one d) (n := 3)
  have h₂ := one_le_pow₀ (gateConstant_one q) (n := 15)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) h₂

lemma coupled_tests (hν : Invariant ν) (g : Geometry s B N) (m : Moments C R)
    (hl : (L ++ M).Nodup) (q : Matrix d d ℂ)
    (hU : ∀ i ∈ L, ∀ j ∈ M, QuantumExchange R i j (U i j).val) :
    ∀ i ∈ L, ∀ j ∈ M, GateTests C (coupledGate U hν g i j) s i j
      (gateConstant q * B) (gateConstant q * B / N) := by
  intro i hi j hj
  have hij : i ≠ j := (List.pairwise_append.mp hl).2.2 i hi j hj
  have hu : QuantumExchange R i j (coupledGate U hν g i j).U := by
    rw [coupledGate_U]
    exact hU i hi j hj
  exact hu.gate_tests g m q hij (coupledGate_T U hν g hij)

/-- The real cost used after taking the difference of the two lists.
Absolute rapidities may be arbitrarily large. -/
theorem rectangular_cost (hν : Invariant ν) (g : Geometry s B N) (m : Moments C R)
    (hl : (L ++ M).Nodup) (hp : Reorders s (L ++ M) (M ++ L) T)
    (hq : q.IsHermitian) (htr : trace q = 0)
    (hU : ∀ i ∈ L, ∀ j ∈ M, QuantumExchange R i j (U i j).val) :
    |traceCost (blockUnitary U L M) (quantumCharge R q L) (quantumCharge R q M) -
      classicalCost ν s q L M T| ≤
      costConstant q * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have hk := g.one.trans (gateConstant_mul q g.one).1
  have hw := (gateConstant_bounds q).2.2.1.trans (gateConstant_mul q g.one).2
  have h := block_cost C (coupledGate U hν g) hν (g.separated hl) hp hk g.scale_one hw
    (fun k _ => (g.small k).trans hk) (m.endpoint g hq htr hl.of_append_left)
    (m.endpoint g hq htr hl.of_append_right) (coupled_tests U hν g m hl q hU)
  rw [coupled_block] at h
  exact h.trans_eq (by unfold costConstant; ring)

end Kpz.Profile.Scatter
