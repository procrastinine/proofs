module

public import Mbl.Sun.Row

/-!
# Positive increments for a family of boundary conditions

Every branch at step n has two predecessors. A large increase above
their average costs probability only at step n. One random variable
on the infinite product space can thus control all finite systems.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Branches

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : ℕ → Type}
    (C : Branches ι τ) {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {ρ w v k : ℕ → ℝ}

def penalty (w v : ℕ → ℝ) (n : ℕ) (t : τ n) (x : Sample n) : ℝ :=
  scaled ((C.run n t).H x) (initialSpin ι n) (w n) (total v n)

def increase (w v : ℕ → ℝ) : (n : ℕ) → τ n → Sample n → ℝ
  | 0 => C.penalty w v 0
  | n+1 => fun t => Fiber.increase (Ω := Sample n) (ι := States ι n)
    (fun s => C.run n (C.tr n t s)) (initialSpin ι n)
    (C.W n t) (w n) (total v n) (w (n+1)) (v (n+1))

def increment (w v : ℕ → ℝ) (n : ℕ) (t : τ n) (ω : ℕ → ℝ) : ℝ :=
  C.increase w v n t (take n ω)

omit [Nonempty ι] in
theorem increment_nonneg (hv : ∀ j, 0 < v j) (n : ℕ) (t : τ n) (ω : ℕ → ℝ) :
    0 ≤ C.increment w v n t ω := by
  cases n with
  | zero => exact scaled_nonneg _ _ _ (total_pos hv 0).le
  | succ n => exact le_max_left _ _

omit [Nonempty ι] in
theorem penalty_step (w v : ℕ → ℝ) (n : ℕ) (t : τ (n+1)) (ω : ℕ → ℝ) :
    C.penalty w v (n+1) t (take (n+1) ω) ≤ C.increment w v (n+1) t ω +
      (C.penalty w v n (C.tr n t false) (take n ω) +
       C.penalty w v n (C.tr n t true) (take n ω)) / 2 := by
  rw [penalty, total_add]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

set_option maxHeartbeats 700000 in
theorem increase_cost (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j) (n : ℕ) (t : τ n) :
    Integrable (C.increase w v n t) (law ν n) ∧
    (∫ x, C.increase w v n t x ∂law ν n) ≤ k n / v n := by
  cases n with
  | zero =>
    refine ⟨scaled_integrable (C.run 0 t).measurable (C.run 0 t).herm (initial_herm _)
      (initial_square _) (h.positive 0) (total v 0) (law ν 0), ?_⟩
    exact (C.scaled_mean h hv 0 t).trans_eq (total_zero (fun j => k j / v j))
  | succ n =>
    let A := fun s => C.run n (C.tr n t s)
    exact ⟨Fiber.increase_integrable (Ω := Sample n) (ι := States ι n) A
      (C.measurable n t) (C.reversing n t) (initial_herm n) (initial_square n)
      (h.positive (n+1)) (h.finer n) (total v n) (v (n+1)) (law ν n) (ν (n+1)),
      Fiber.increase_average (μ := law ν n) (ν := ν (n+1)) (Ω := Sample n) (ι := States ι n) A
        (C.measurable n t) (C.reversing n t) (initial_herm n) (initial_square n)
        (h.density (n+1)) (h.positive (n+1)) (h.finer n) (total_pos hv n) (hv (n+1))
        (h.finite n t) (h.mean n t)⟩

theorem increment_cost (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j) (n : ℕ) (t : τ n) :
    Integrable (C.increment w v n t) (Measure.infinitePi ν) ∧
    (∫ ω, C.increment w v n t ω ∂Measure.infinitePi ν) ≤ k n / v n := by
  have hp := C.increase_cost h hv n t
  rw [← take_law ν n] at hp
  rw [integral_map (take_measurable n).aemeasurable hp.1.aestronglyMeasurable] at hp
  exact ⟨hp.1.comp_measurable (take_measurable n), hp.2⟩

end Mbl.Sun.Sequence.Branches
