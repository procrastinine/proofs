import Kpz.ThermalState.Decay

/-!
# Stability of a finite Gibbs state under deletion of a distant bond

Restoring or deleting a bond changes the Gibbs functional by a
connected correlation with the ratio of thermal weights. Approximating
that ratio locally and applying exponential clustering gives a bound
uniform over all the remaining bonds.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {a b t : ℕ} {M β : ℝ}

theorem ratio_expectation (η : Bond d) (S T : Finset (Fin n)) (β : ℝ) :
    gibbs (bondEnergy η S) β (correction η T S β) =
      partition (bondEnergy η T) β / partition (bondEnergy η S) β := by
  rw [gibbs, correction, ← Matrix.mul_assoc, trace_mul_cycle, weight_neg_mul, Matrix.one_mul]
  rfl

theorem change_expectation (η : Bond d) (S T : Finset (Fin n)) (β : ℝ) (A : Obs d (n+1)) :
    gibbs (bondEnergy η T) β A - gibbs (bondEnergy η S) β A =
      connected (bondEnergy η S) β A (correction η T S β) *
        gibbs (bondEnergy η T) β (correction η S T β) := by
  have ht := partition_ne_zero _ β (bondEnergy_herm η T)
  have hs := partition_ne_zero _ β (bondEnergy_herm η S)
  have he : gibbs (bondEnergy η S) β (A * correction η T S β) =
      trace (weight (bondEnergy η T) β * A) / partition (bondEnergy η S) β := by
    rw [gibbs, correction, ← Matrix.mul_assoc A, ← Matrix.mul_assoc,
      trace_mul_cycle, ← Matrix.mul_assoc, weight_neg_mul, Matrix.one_mul,
      trace_mul_comm]
  rw [connected, he, ratio_expectation, ratio_expectation, gibbs, gibbs]
  field_simp

omit [NeZero d] in
theorem connected_sub_second (L : Obs d n) (β : ℝ) (X Y Z : Obs d n) :
    connected L β X (Y-Z) = connected L β X Y - connected L β X Z := by
  rw [connected, connected, connected, Matrix.mul_sub, gibbs_sub, gibbs_sub, mul_sub]
  abel

omit [NeZero d] in
theorem connected_swap {X Y : Obs d n} (L : Obs d n) (β : ℝ) (hc : Commute X Y) :
    connected L β X Y = connected L β Y X := by
  rw [connected, connected, hc.eq, mul_comm]

namespace Buffer
variable (B : Buffer M)

/-- Constant for changing one bond. -/
def change := (B.coeff + 2) * M^2

theorem change_pos : 0 < B.change := by
  have hp := B.coeff_pos
  have hm := one_pos.trans_le B.one_le
  unfold change
  positivity

end Buffer

variable (η : Bond d) (S : Finset (Fin n)) (B : Buffer M)
  (hβ : correctionBound η β ≤ M)

theorem half_correction {η : Bond d} (hβ : correctionBound η β ≤ M) :
    correctionBound η (β/2) ≤ M :=
  (correctionBound_mono η (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
                              linarith [abs_nonneg β] : |β/2| ≤ |β|)).trans hβ

include hβ

theorem change_bound (j : Fin n) (A : Obs d (n+1)) (ht : t ≤ n)
    (hf : ‖connected (bondEnergy η S) β A (localCorrection η (S.erase j) S β j t)‖ *
      B.q^t ≤ B.coeff * ‖A‖ * M) :
    ‖gibbs (bondEnergy η (S.erase j)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  let E := correction η (S.erase j) S β
  let F := localCorrection η (S.erase j) S β j t
  have hp := B.qpos
  have hm := one_pos.trans_le B.one_le
  have hd : ‖E-F‖ ≤ M * (1/2)^t := by
    rw [norm_sub_rev]
    exact (localCorrection_sub η j (S.erase j) S β
      (fun i hi => (erase_agrees S j i hi).symm) ht).trans
      (mul_le_mul_of_nonneg_right (by unfold correctionBound at hβ; linarith [localityFactor_pos η β]) (by positivity))
  have he : ‖connected (bondEnergy η S) β A (E-F)‖ * B.q^t ≤ 2 * ‖A‖ * M := by
    calc
      _ ≤ 2 * ‖A‖ * ‖E-F‖ * B.q^t := mul_le_mul_of_nonneg_right
        (norm_connected _ _ (bondEnergy_herm _ _) _ _) (pow_nonneg hp.le _)
      _ ≤ 2 * ‖A‖ * (M * (1/2)^t) * B.q^t := by gcongr
      _ = 2 * ‖A‖ * M * (B.q^t * (1/2)^t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (B.power_le_two _)
  have hfull : ‖connected (bondEnergy η S) β A E‖ * B.q^t ≤
      2 * ‖A‖ * M + B.coeff * ‖A‖ * M := by
    rw [connected_sub_second] at he
    have h := norm_add_le (connected (bondEnergy η S) β A E - connected (bondEnergy η S) β A F)
      (connected (bondEnergy η S) β A F)
    rw [sub_add_cancel] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)).trans ?_
    rw [add_mul]
    exact add_le_add he hf
  have hrev := (norm_gibbs_le _ (correction η S (S.erase j) β) β
    (bondEnergy_herm η (S.erase j))).trans (controlled_erase η S β j hβ).norm
  rw [change_expectation, norm_mul, mul_right_comm]
  have hc := B.coeff_pos
  exact (mul_le_mul hfull hrev (norm_nonneg _) (by positivity)).trans_eq
    (by unfold Buffer.change; ring)

theorem change_right (j : Fin n) {A : Obs d (n+1)} (ha : Before a A)
    (hg : a + 3*t + 1 ≤ j.succ.val) :
    ‖gibbs (bondEnergy η (S.erase j)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  refine change_bound η S B hβ j A (by omega) ?_
  have hl := localCorrection_after η j (S.erase j) S β t
  refine (finite_decay η S B (half_correction hβ) ha hl (by omega)
    (Or.inr (by omega : a + 2*t + 1 ≤ j.succ.val-t))).trans ?_
  have hh := (localCorrection_norm η j (S.erase j) S β
    (fun i hi => (erase_agrees S j i hi).symm) t).trans hβ
  have h := B.coeff_pos
  gcongr

theorem change_left (j : Fin n) {A : Obs d (n+1)} (ha : After b A)
    (hb : b ≤ n+1) (hg : j.succ.val + 3*t + 2 ≤ b) :
    ‖gibbs (bondEnergy η (S.erase j)) β A - gibbs (bondEnergy η S) β A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  refine change_bound η S B hβ j A (by omega) ?_
  have hl := localCorrection_before η j (S.erase j) S β t
  rw [connected_swap _ _ (commute_separate hl (ha.weaken (by omega))).symm]
  refine (finite_decay η S B (half_correction hβ) hl ha hb
    (Or.inr (by omega : j.succ.val+t+1 + 2*t + 1 ≤ b))).trans ?_
  have hh := (localCorrection_norm η j (S.erase j) S β
    (fun i hi => (erase_agrees S j i hi).symm) t).trans hβ
  have h := B.coeff_pos
  rw [mul_right_comm B.coeff ‖A‖]
  gcongr

end Kpz.ThermalState
