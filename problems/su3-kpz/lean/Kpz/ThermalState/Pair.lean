import Kpz.ThermalState.Bulk
import Kpz.ThermalState.Invariance

/-!
# Bulk spin correlation

The same spin is inserted at both ends of a local block. Its bulk
expectation is real for a Hermitian spin and defines an even function
of the signed displacement. A zero one-point function then gives
uniform exponential decay in finite and infinite volume.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable {m t : ℕ} {M β : ℝ} {η : Bond d} {q : One d}

omit [NeZero d] in
theorem loc_before (i : Fin n) (q : One d) : Before (i.val+1) (loc i q) :=
  fun _ hi => comm_loc_of_ne (by omega) q

omit [NeZero d] in
theorem loc_after (i : Fin n) (q : One d) : After i.val (loc i q) :=
  fun _ hi => comm_loc_of_ne (by omega) q

/-- A spin observable with vanishing finite-volume expectation. -/
def ZeroSpin (η : Bond d) (β : ℝ) (q : One d) :=
  ∀ n : ℕ, ∀ i : Fin n, gibbs (η.HZ 0 n) β (loc i q) = 0

theorem zeroSpin_act {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : Two d}
    (he : η.h = toCfg h) (hi : Invariant V h) (v : Fin N → ℝ) (β : ℝ) :
    ZeroSpin η β (V.act v) := fun _ i => gibbs_loc_act he hi 0 i v β

/-- Two spins separated by `m` lattice steps, in the smallest containing block. -/
def pairMatrix (q : One d) (m : ℕ) := loc (0 : Fin (m+1)) q * loc (Fin.last m) q

theorem pairMatrix_norm (q : One d) (m : ℕ) : ‖pairMatrix q m‖ ≤ ‖q‖^2 := by
  rw [pairMatrix, sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_loc_op_le _ _) (norm_loc_op_le _ _)
    (norm_nonneg _) (norm_nonneg _))

omit [NeZero d] in
theorem pair_comm (q : One d) (i j : Fin n) : loc i q * loc j q = loc j q * loc i q := by
  by_cases h : i = j
  · rw [h]
  exact loc_comm h _ _

omit [NeZero d] in
theorem pairMatrix_herm (hq : qᴴ = q) (m : ℕ) : (pairMatrix q m)ᴴ = pairMatrix q m := by
  rw [pairMatrix, conjTranspose_mul, conjTranspose_loc, conjTranspose_loc, hq, pair_comm]

/-- The equilibrium spin two-point function on the integer lattice. -/
def spinCorrelation (η : Bond d) (q : One d) (β : ℝ) (z : ℤ) :=
  (bulkValue η β (pairMatrix q z.natAbs)).re

theorem spinCorrelation_even (η : Bond d) (q : One d) (β : ℝ) (z : ℤ) :
    spinCorrelation η q β (-z) = spinCorrelation η q β z := by
  unfold spinCorrelation
  rw [Int.natAbs_neg]

theorem spinCorrelation_coe (η : Bond d) (hq : qᴴ = q) (β : ℝ) (z : ℤ) :
    (spinCorrelation η q β z : ℂ) = bulkValue η β (pairMatrix q z.natAbs) := by
  have ht := window_tendsto η β (pairMatrix q z.natAbs)
  apply tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp
    ((Complex.continuous_re.tendsto _).comp ht))
  refine ht.congr (fun i => ?_)
  simp only [Function.comp_apply, openWindow]
  symm
  refine gibbs_ofReal ?_ _ ?_
  · rw [HZ_all]
    exact bondEnergy_herm _ _
  · rw [← pad_adjoint (by omega), pairMatrix_herm hq]

theorem pair_window (η : Bond d) (β : ℝ) (q : One d) (i j : Fin (n+1)) :
    gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q) =
      openWindow η β (pairMatrix q (offset i j).natAbs) (min i.val j.val) (n - max i.val j.val) := by
  rw [window_eq η β _ (by unfold offset; omega :
    min i.val j.val + (offset i j).natAbs + (n - max i.val j.val) = n)]
  have h : min i.val j.val + ((offset i j).natAbs+1) ≤ n+1 := by unfold offset; omega
  rw [pairMatrix, padL_mul h]
  rcases le_total i j with hi|hi
  · rw [padL_loc h 0 0 i (by simp only [Fin.val_zero]; omega),
      padL_loc h 0 (Fin.last _) j (by simp only [Fin.val_last, offset]; omega)]
  · rw [padL_loc h 0 0 j (by simp only [Fin.val_zero]; omega),
      padL_loc h 0 (Fin.last _) i (by simp only [Fin.val_last, offset]; omega), pair_comm q i j]

variable (B : Buffer M) (hβ : correctionBound η β ≤ M) (hz : ZeroSpin η β q)
include hβ hz

theorem pair_decay_le (i j : Fin (n+1)) (_hi : i ≤ j) (hg : t = 0 ∨ i.val + 2*t + 2 ≤ j.val) :
    ‖gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q)‖ * B.q^t ≤ B.coeff * ‖q‖^2 := by
  have hc := finite_decay η univ B (half_correction hβ) (loc_before i q) (loc_after j q)
    (by omega) (t := t) (by omega)
  rw [← HZ_all, connected, hz _ i, zero_mul, sub_zero] at hc
  have hh := B.coeff_pos
  refine hc.trans ?_
  rw [mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_loc_op_le _ _) (norm_loc_op_le _ _)
    (norm_nonneg _) (norm_nonneg _)) hh.le

theorem pair_decay (i j : Fin (n+1)) (hg : t = 0 ∨ 2*t+2 ≤ (offset i j).natAbs) :
    ‖gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q)‖ * B.q^t ≤ B.coeff * ‖q‖^2 := by
  unfold offset at hg
  rcases le_total i j with hi|hi
  · exact pair_decay_le B hβ hz i j hi (by omega)
  · rw [pair_comm]
    exact pair_decay_le B hβ hz j i hi (by omega)

theorem pair_bulk_decay (z : ℤ) (hg : t = 0 ∨ 2*t+2 ≤ z.natAbs) :
    |spinCorrelation η q β z| * B.q^t ≤ B.coeff * ‖q‖^2 := by
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (pow_nonneg B.qpos.le _)).trans ?_
  apply le_of_tendsto ((window_tendsto η β (pairMatrix q z.natAbs)).norm.mul_const _)
  apply Eventually.of_forall
  intro i
  let a : Fin (i+z.natAbs+i+1) := ⟨i,by omega⟩
  let b : Fin (i+z.natAbs+i+1) := ⟨i+z.natAbs,by omega⟩
  have h : i+(z.natAbs+1) ≤ i+z.natAbs+i+1 := by omega
  rw [openWindow, pairMatrix, padL_mul h, padL_loc h 0 0 a (by simp [a]),
    padL_loc h 0 (Fin.last _) b (by simp [b])]
  exact pair_decay_le B hβ hz _ _ (by simp [a,b]) (by simp only [a,b]; omega)

end Kpz.ThermalState
