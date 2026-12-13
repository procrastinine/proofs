module

public import Quench.Potts.Rectangles.BulkPartition

/-!
# The thermal pressure between two finite-circumference differences
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Spatial

variable (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] {β : ℝ} {n : ℕ}

/-- The action per site, equal to inverse temperature times free energy per site
at positive inverse temperatures. -/
def bulkAction (β : ℝ) := ⨆ n : ℕ, freeAction C β (n+1) / ((n+1:ℕ):ℝ)

/-- The logarithm of the Gibbs partition function per site, normalized
by the zero-temperature bulk energy. -/
def excessPressure (β : ℝ) := β * bulkEnergy C - bulkAction C β

theorem pressure_limit (hβ : 0 ≤ β) :
    Tendsto (fun n : ℕ => log (ring C (bulkEnergy C) β n)/n) atTop
      (𝓝 (excessPressure C β)) := by
  refine ((freeAction_limit C hβ).const_sub (β*bulkEnergy C)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [log_ring,sub_div,← mul_assoc,mul_right_comm β, mul_div_cancel_right₀ _ (by positivity)]

theorem log_partition_split (hβ : 0 ≤ β) (n : ℕ) :
    log (ring C (bulkEnergy C) β n) =
      n * excessPressure C β + (ringAction C hβ).defect n := by
  rw [log_ring,excessPressure,RingCost.defect]
  change _ = n*(β*bulkEnergy C - bulkAction C β) + (n*bulkAction C β - freeAction C β n)
  ring

theorem pressure_sandwich (hβ : 0 ≤ β) (hn : 0 < n) :
    log (ring C (bulkEnergy C) β (2*n)) - log (ring C (bulkEnergy C) β n) ≤
      n * excessPressure C β ∧
    n * excessPressure C β ≤ log (ring C (bulkEnergy C) β n) := by
  rw [log_partition_split C hβ,log_partition_split C hβ,Nat.cast_mul,Nat.cast_ofNat]
  have h := (ringAction C hβ).defect_le hn (show n ≤ 2*n by omega)
  exact ⟨by linarith,le_add_of_nonneg_right ((ringAction C hβ).defect_nonneg hn)⟩

theorem action_le_bulk (hβ : 0 ≤ β) : bulkAction C β ≤ β*bulkEnergy C := by
  refine le_of_tendsto (freeAction_limit C hβ) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity), mul_right_comm,mul_assoc]
  exact (freeAction_ceiling C β n).trans (mul_le_mul_of_nonneg_left
    ((ringEnergy C).upper hn) hβ)

end Quench.Potts
end
