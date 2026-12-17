import Kpz.YangianRange.RowShift

/-!
# The open Hamiltonian and the derivative of a regular row

Each additional crossing contributes just one more copy of the
two-site bond. Only the initial term acts on the probe.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row

open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

omit [NeZero d] in
lemma product {ι : Type} [Fintype ι] [DecidableEq ι] {M W : ℝ → Mat ι}
    (hm : Smooth M) (hw : Smooth W) (hu : (M 0)ᴴ * M 0 = 1) :
    generator (fun u => M u * W u) = generator W + sweep (W 0) (generator M) := by
  have he := ((smooth_diff hm 0).mul (smooth_diff hw 0)).deriv
  change deriv (fun u => M u * W u) 0 = _ at he
  rw [generator, he, conjTranspose_mul, mul_add, ← mul_assoc _ _ (deriv W _),
      mul_assoc _ _ (M _), hu, mul_one, add_comm]
  simp only [generator, sweep, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]

lemma placed_generator [NeZero L] (i : Fin L) :
    generator (Q.placed i) = thA i Q.h8 := by
  have he := iterated_linear ((thA (α := Fin d) (d := d) i).toLinearMap.restrictScalars ℝ)
    Q.smooth_R 1 0
  rw [iteratedDeriv_one, iteratedDeriv_one] at he
  rw [generator, show deriv (Q.placed i) 0 = thA i (deriv Q.R 0) from he,
    Q.placed_star, Q.regular, swapM_herm, ← map_mul, ← map_smul, Q.derivative]

lemma step [NeZero L] (m : ℕ) :
    generator (walk Q (0:Fin L) (m+1)) =
      generator (walk Q (0:Fin L) m) +
        sweep (walk Q (0:Fin L) m 0) (thA (m:Fin L) Q.h8) := by
  rw [walk_last, zero_add, product (Q.smooth_placed _) (walk_smooth Q _ _)
    (Q.placed_unitary _ _).1, placed_generator]

lemma partial_generator (m : ℕ) (hm : m ≤ n) :
    generator (walk Q (0:Fin (n+1)) (m+1)) =
      thA (0:Fin (n+1)) Q.h8 +
        phys (∑ i ∈ range m, padL d 0 (n+1) i 2 (toCfg Q.h8)) := by
  induction m with
  | zero =>
    have he : walk Q (0:Fin (n+1)) (0+1) = Q.placed 0 := by
      rw [walk_last, walk_zero]
      simp
    rw [he, placed_generator]
    simp [phys]
  | succ m ih =>
    let j : Fin n := ⟨m,hm⟩
    have hj : ((m+1:ℕ):Fin (n+1)) = j.succ := by
      exact Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_succ])
    rw [step, ih (by omega), hj, two_sites Q j, sum_range_succ, add_assoc]
    exact congrArg (_ + ·) ((siteHom (Fin d) (Cfg d (n+1))).map_add _ _).symm

theorem walk_generator (n : ℕ) :
    generator (walk Q (0:Fin (n+1)) (n+1)) =
      thA (0:Fin (n+1)) Q.h8 + phys (interval (toCfg Q.h8) (n+1)) := by
  simpa only [interval, Nat.add_sub_cancel] using partial_generator Q n (le_refl n)

theorem bond_interval (η : Bond d) (n : ℕ) : η.HZ 0 (n+1) = interval η.h (n+1) := by
  rw [HZ_bonds, interval, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Bond.bondF, dite_eq_left (by omega), sub_zero, Int.toNat_natCast]

end Kpz.Yangian.Range.Row
