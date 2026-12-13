module

public import Mbl.Sun.Branches

/-!
# An estimate uniform in the choice of the right boundary

The estimate for each specified Hamiltonian is uniform in the number
of boundary conditions. No assumption of finite range is used.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Branches

open Matrix MeasureTheory Mbl.Memory Filter
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {τ : ℕ → Type}
    (C : Branches ι τ) {ν : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]
    {ρ w v k : ℕ → ℝ}

def total (v : ℕ → ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), v j

theorem total_zero (v : ℕ → ℝ) : total v 0 = v 0 := by simp [total]

theorem total_add (v : ℕ → ℝ) (n : ℕ) : total v (n+1) = total v n + v (n+1) :=
  Finset.sum_range_succ v (n+1)

theorem total_pos (hv : ∀ j, 0 < v j) (n : ℕ) : 0 < total v n :=
  Finset.sum_pos (fun j _ => hv j) (by simp)

set_option maxHeartbeats 600000 in
theorem scaled_mean (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j) (n : ℕ) (t : τ n) :
    (∫ x, scaled ((C.run n t).H x) (initialSpin ι n) (w n) (total v n) ∂law ν n) ≤
    total (fun j => k j / v j) n := by
  induction n with
  | zero =>
    rw [total_zero, total_zero]
    exact (scaled_start (C.herm t) (C.start t) (h.density 0) (h.positive 0) (hv 0)).trans
      (div_le_div_of_nonneg_right (h.start t) (hv 0).le)
  | succ n ih =>
    rw [total_add, total_add (fun j => k j / v j)]
    exact Fiber.scaled_average (Ω := Sample n) (ι := States ι n)
      (fun s => C.run n (C.tr n t s)) (C.measurable n t) (C.reversing n t)
      (initial_herm n) (initial_square n) (h.density (n+1))
      (h.positive (n+1)) (h.finer n) (total_pos hv n) (hv (n+1))
      (h.finite n t) (h.mean n t) (fun s => ih (C.tr n t s))

theorem memory (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j) (n : ℕ) (t : τ n) :
    (∫ ω, (⨆ u, 1 - C.amplitude n t ω u) ∂Measure.infinitePi ν) ≤
      2 * total v n * total (fun j => k j / v j) n := by
  change (∫ ω, C.loss n t ω ∂Measure.infinitePi ν) ≤ _
  rw [C.loss_integral ν n t]
  have hi := worst_integrable (C.run n t).measurable (C.run n t).herm
    (initial_herm n) (initial_square n) (law ν n)
  have he := scaled_integrable (C.run n t).measurable (C.run n t).herm
    (initial_herm n) (initial_square n) (h.positive n) (total v n) (law ν n)
  refine (integral_mono hi (he.const_mul (2 * total v n)) ?_).trans ?_
  · exact fun x => worst_le_scaled ((C.run n t).herm x)
      (initial_herm n) (initial_square n) (h.positive n) (total_pos hv n)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (C.scaled_mean h hv n t)
      (mul_nonneg (by norm_num) (total_pos hv _).le)

theorem total_le {K : ℝ} (hv : ∀ j, 0 < v j) (h : ∀ j, k j ≤ K * (v j)^2) (n : ℕ) :
    total (fun j => k j / v j) n ≤ K * total v n := by
  unfold total
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (div_le_iff₀ (hv j)).mpr ?_
  exact (h j).trans_eq (by ring)

theorem memory_sum (h : C.Costs ν ρ w k) (hv : ∀ j, 0 < v j)
    {K : ℝ} (hk : ∀ j, k j ≤ K * (v j)^2) (n : ℕ) (t : τ n) :
    (∫ ω, (⨆ u, 1 - C.amplitude n t ω u) ∂Measure.infinitePi ν) ≤ 2 * K * (total v n)^2 :=
  (C.memory h hv n t).trans
    ((mul_le_mul_of_nonneg_left (total_le hv hk n)
      (mul_nonneg (by norm_num) (total_pos hv n).le)).trans_eq (by ring))

end Mbl.Sun.Sequence.Branches
