module

public import Mbl.Sun.BranchIncrease

/-!
# An upper bound for all lengths on the same sample

If a nonnegative random variable dominates the increase at each step,
their partial sums dominate all the penalties at once. Finite sets of
boundary conditions permit such a bound by summing the increases.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Branches

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : ℕ → Type}
    (C : Branches ι τ) {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {ρ w v k : ℕ → ℝ}

abbrev Disorder := ℕ → ℝ

structure Allowance (w v : ℕ → ℝ) (Y : ℕ → Disorder → ℝ) : Prop where
  nonneg : ∀ j ω, 0 ≤ Y j ω
  dominates : ∀ j t ω, C.increment w v j t ω ≤ Y j ω

variable {Y : ℕ → Disorder → ℝ}

omit [Nonempty ι] in
theorem Allowance.prefix (h : C.Allowance w v Y) (n : ℕ) (t : τ n) (ω : Disorder) :
    C.penalty w v n t (take n ω) ≤ total (fun j => Y j ω) n := by
  induction n with
  | zero =>
    rw [total_zero]
    exact h.dominates 0 t ω
  | succ n ih =>
    rw [total_add, add_comm _ (Y (n+1) ω)]
    refine (C.penalty_step w v n t ω).trans (add_le_add (h.dominates _ t ω) ?_)
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      ((add_le_add (ih _) (ih _)).trans_eq (by ring))

theorem loss_mem (n : ℕ) (t : τ n) (ω : Disorder) : C.loss n t ω ∈ Set.Icc (0:ℝ) 2 :=
  worst_mem ((C.run n t).herm _) (initial_herm n) (initial_square n)

theorem loss_measurable (n : ℕ) (t : τ n) : Measurable (C.loss n t) :=
  (worst_measurable (C.run n t).measurable (C.run n t).herm
    (initial_herm _) (initial_square _)).comp (take_measurable _)

theorem Allowance.bound (h : C.Allowance w v Y) (hw : ∀ j, 0 < w j)
    (hv : ∀ j, 0 < v j) (hs : Summable v) (n : ℕ) (t : τ n) (ω : Disorder) :
    C.loss n t ω ≤ min 2 (2 * (∑' j, v j) * total (fun j => Y j ω) n) := by
  refine le_min (C.loss_mem n t ω).2 ?_
  have ht : total v n ≤ ∑' j, v j := hs.sum_le_tsum _ (fun j _ => (hv j).le)
  refine (worst_le_scaled ((C.run n t).herm (take n ω)) (initial_herm _)
    (initial_square _) (hw n) (total_pos hv n)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (Allowance.prefix C h n t ω)
    (scaled_nonneg _ _ _ (total_pos hv n).le)
    (mul_nonneg (by norm_num) ((total_pos hv n).le.trans ht))

section Finite

variable [∀ n, Fintype (τ n)]

def rowIncrease (w v : ℕ → ℝ) (n : ℕ) (ω : Disorder) :=
  ∑ t : τ n, C.increment w v n t ω

omit [Nonempty ι] in
theorem row_allowance (hv : ∀ j, 0 < v j) : C.Allowance w v (C.rowIncrease w v) := by
  refine ⟨fun n ω => Finset.sum_nonneg (fun _ _ => C.increment_nonneg hv n _ ω), ?_⟩
  exact fun n t ω => Finset.single_le_sum (f := fun a => C.increment w v n a ω)
    (fun a _ => C.increment_nonneg hv n a ω) (Finset.mem_univ t)

theorem row_cost (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j) (n : ℕ) :
    Integrable (C.rowIncrease w v n) (Measure.infinitePi ν) ∧
    (∫ ω, C.rowIncrease w v n ω ∂Measure.infinitePi ν) ≤
      Fintype.card (τ n) * k n / v n := by
  have ht := C.increment_cost h hv n
  unfold rowIncrease
  refine ⟨integrable_finsetSum _ (fun t _ => (ht t).1), ?_⟩
  rw [integral_finsetSum _ (fun t _ => (ht t).1)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun t _ => (ht t).2)).trans_eq ?_
  simp [nsmul_eq_mul, mul_div_assoc]

end Finite
end Mbl.Sun.Sequence.Branches
