import Kpz.ThermalState.BlockPositive
import Kpz.ThermalState.Window

/-!
# Decomposing a Gibbs weight at the first positive interval

The signed sum has positive definite coefficients for the fixed
activity. The recursion can now be read in the other direction.
It gives an exact decomposition into a first positive block followed
by the Gibbs weight on the remainder of the interval.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows
variable {j k l : ℕ}
variable (η : Bond d) (β : ℝ) (n : ℕ)

/-- The positive density of one block on `n+1` sites without padding. -/
def single := density η β n (activity η β) n

theorem single_pos : (single η β n).PosDef := positive η β n

theorem one_site : single η β 0 = 1 := by
  have h : (univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
  rw [single, density, signed_zero, raw, bonds_full, h, bondEnergy, sum_empty]
  simp [weight]

/-- The uncut weight on all sites strictly after `j`. -/
def tailWeight (j : ℕ) :=
  weight (bondEnergy η (fromSite (bonds n n ∅) (j+1))) β

theorem tail_after (j : ℕ) : After (j+1) (tailWeight η β n j) :=
  (fromSite_after _ _ _).boltzmann _

theorem pad_prefix (hk : k ≤ n) (S : Finset ℕ) :
    padL d 0 (n+1) 0 (k+1) (raw η β k k S) = raw η β n k S := by
  have h : 0+(k+1) ≤ n+1 := by omega
  rw [raw, raw, pad_weight h]
  congr 1
  rw [bondEnergy, map_sum, bondEnergy]
  refine sum_bij (fun i _ => ⟨i.val,by omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have hh := mem_bonds.mp hi
    exact mem_bonds.mpr hh
  · intro i hi j hj he
    have hh := congrArg Fin.val he
    exact Fin.ext hh
  · intro j hj
    have hh := mem_bonds.mp hj
    exact ⟨⟨j.val,hh.1⟩,mem_bonds.mpr hh,rfl⟩
  · intro i hi
    rw [pad_bond η h, Int.natCast_zero, zero_add]

theorem pad_single (hk : k ≤ n) :
    padL d 0 (n+1) 0 (k+1) (single η β k) = density η β n (activity η β) k := by
  simp only [single, density, signedSum, map_sum, ← Complex.coe_smul, map_smul,
    pad_prefix η β n hk]

theorem pad_tail (hr : j+1+k = n) :
    padL d 0 (n+1) (j+1) (k+1) (weight (η.HZ 0 (k+1)) β) = tailWeight η β n j := by
  have h : j+1+(k+1) ≤ n+1 := by omega
  rw [pad_weight h, pad_energy η h, tailWeight, bonds_full]
  have he : untilSite (univ : Finset (Fin n)) (j+1) (j+1+(k+1)) = fromSite univ (j+1) := by
    ext i
    rw [untilSite, mem_filter, and_iff_left (by omega)]
  rw [he]

theorem density_before (p : ℝ) (j : ℕ) : Before (j+1) (density η β n p j) :=
  Avoid.sum _ _ fun S _ => ((bonds_before η j S).boltzmann β).real _

theorem partial_decomposition (p : ℝ) (hl : l ≤ n) :
    signedSum η β n p n l =
      raw η β n n ∅ - p • ∑ j ∈ range l, density η β n p j * tailWeight η β n j := by
  induction l with
  | zero => rw [signed_zero, range_zero, sum_empty, smul_zero, sub_zero]
  | succ l ih =>
    rw [signed_step η β n p hl, ih (Nat.le_of_succ_le hl),
      sum_range_succ, smul_add, sub_add_eq_sub_sub]
    rfl

/-- Exact first-interval decomposition on `n+1` sites. -/
theorem decompose :
    weight (η.HZ 0 (n+1)) β = single η β n +
      activity η β • ∑ j ∈ range n, density η β n (activity η β) j * tailWeight η β n j := by
  rw [single, density, partial_decomposition η β n _ le_rfl, sub_add_cancel, raw_full]

end Kpz.ThermalState.Block
