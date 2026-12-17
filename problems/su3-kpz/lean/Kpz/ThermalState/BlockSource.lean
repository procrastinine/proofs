import Kpz.ThermalState.BlockOutput

/-!
# The contribution from a partial final block

Start at a renewal and look n spins to the right. The source term
retains exactly the blocks of length greater than n. Averaging over
all such observations costs at most the mean block length for a
contractive test.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

namespace Law
variable (L : Law)

/-- The length law indexed by the physical number of sites. -/
def physicalWeight : ℕ → ℝ
  | 0 => 0
  | j+1 => L.w j

theorem physical_nonneg (j : ℕ) : 0 ≤ L.physicalWeight j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact (L.wpos j).le

theorem physical_mass : HasSum L.physicalWeight 1 := by
  simpa only [sum_range_one, physicalWeight, add_zero] using
    (hasSum_nat_add_iff (f := L.physicalWeight) (g := 1) 1).mp L.normalized

theorem physical_mean : HasSum (fun n : ℕ => (n:ℝ) * L.physicalWeight n) L.c⁻¹ := by
  simpa only [sum_range_one, physicalWeight, mul_zero, add_zero] using
    (hasSum_nat_add_iff (f := fun n : ℕ => (n:ℝ) * L.physicalWeight n) (g := L.c⁻¹) 1).mp
      L.mean

/-- Observation at n when the first block is longer than n. -/
def source (Epre : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑' j, (L.w (j+n):ℂ) * Epre (j+n) n

theorem source_norm {Epre : ℕ → ℕ → ℂ} (h : ∀ j n, n ≤ j → ‖Epre j n‖ ≤ 1) (n : ℕ) :
    ‖L.source Epre n‖ ≤ L.survival n := by
  have he : HasSum (fun j => L.w (j+n)) (L.survival n) := by
    simpa only [Nat.add_comm n] using L.survival_mass n
  have hb (j : ℕ) : ‖(L.w (j+n):ℂ) * Epre (j+n) n‖ ≤ L.w (j+n) := by
    rw [norm_mul, Complex.norm_of_nonneg (L.wpos _).le]
    exact mul_le_of_le_one_right (L.wpos _).le (h _ _ (by omega))
  have hs := Summable.of_norm_bounded he.summable hb
  exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hb he.summable).trans_eq
    he.tsum_eq)

theorem source_bound {Epre : ℕ → ℕ → ℂ} (h : ∀ j n, n ≤ j → ‖Epre j n‖ ≤ 1) :
    Summable (L.source Epre) ∧ (∑' n, ‖L.source Epre n‖) ≤ L.c⁻¹ := by
  have hs := Summable.of_norm_bounded L.survival_summable (L.source_norm h)
  refine ⟨hs, (hs.norm.tsum_le_tsum (L.source_norm h) L.survival_summable).trans_eq ?_⟩
  apply mul_left_cancel₀ L.cpos.ne'
  rw [L.survival_norm, mul_inv_cancel₀ L.cpos.ne']

theorem shift_convolution (E Y : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ range n, (L.w j:ℂ) * E j * Y (n-j-1) =
      ∑ j ∈ range (n+1), (L.physicalWeight (n-j):ℂ) * E (n-j-1) * Y j := by
  conv_rhs => rw [← sum_range_reflect, sum_range_succ']
  rw [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_self, physicalWeight,
    Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show n-(n-(j+1)) = j+1 by omega, physicalWeight, Nat.add_sub_cancel,
    show n-(j+1) = n-j-1 by omega]

end Law
end Kpz.ThermalState.Block
