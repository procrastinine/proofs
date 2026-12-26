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

omit [NeZero d] in
/-- Two Gibbs expectations differ by a connected correlation with the ratio of the weights. -/
theorem change_expectation {K L E F : Obs d n} (hK : partition K β ≠ 0) (hL : partition L β ≠ 0)
    (he : weight L β = E * weight K β) (hf : weight K β = F * weight L β) (A : Obs d n) :
    gibbs L β A - gibbs K β A = connected K β A E * gibbs L β F := by
  have h₁ : gibbs K β E = partition L β / partition K β := by
    rw [gibbs, trace_mul_comm, ← he]
    rfl
  have h₂ : gibbs L β F = partition K β / partition L β := by
    rw [gibbs, trace_mul_comm, ← hf]
    rfl
  have h₃ : gibbs K β (A * E) = trace (weight L β * A) / partition K β := by
    rw [gibbs, trace_mul_comm, Matrix.mul_assoc, ← he, trace_mul_comm]
  rw [connected, h₃, h₁, h₂, gibbs, gibbs]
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

variable (η : Bond d) (S : Finset (Fin n)) {f : One d} (hf : η.Conserves f) (hh : fᴴ = f) (B : Buffer M)
  (hβ : correctionBound η β ≤ M)

theorem half_correction {η : Bond d} (hβ : correctionBound η β ≤ M) :
    correctionBound η (β/2) ≤ M :=
  (correctionBound_mono η (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
                              linarith [abs_nonneg β] : |β/2| ≤ |β|)).trans hβ

include hf hh hβ

theorem change_bound (j : Fin n) (A : Obs d (n+1)) (ht : t ≤ n)
    (hF : ‖connected (polarized η S β f 0 (n+1)) 1 A (localCorrection η (S.erase j) S β j t)‖ *
      B.q^t ≤ B.coeff * ‖A‖ * M) :
    ‖gibbs (polarized η (S.erase j) β f 0 (n+1)) 1 A - gibbs (polarized η S β f 0 (n+1)) 1 A‖ *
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
  have he : ‖connected (polarized η S β f 0 (n+1)) 1 A (E-F)‖ * B.q^t ≤ 2 * ‖A‖ * M := by
    calc
      _ ≤ 2 * ‖A‖ * ‖E-F‖ * B.q^t := mul_le_mul_of_nonneg_right
        (norm_connected _ _ (polarized_herm η S β hh _ _) _ _) (pow_nonneg hp.le _)
      _ ≤ 2 * ‖A‖ * (M * (1/2)^t) * B.q^t := by gcongr
      _ = 2 * ‖A‖ * M * (B.q^t * (1/2)^t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (B.power_le_two _)
  have hfull : ‖connected (polarized η S β f 0 (n+1)) 1 A E‖ * B.q^t ≤
      2 * ‖A‖ * M + B.coeff * ‖A‖ * M := by
    rw [connected_sub_second] at he
    have h := norm_add_le (connected (polarized η S β f 0 (n+1)) 1 A E - connected (polarized η S β f 0 (n+1)) 1 A F)
      (connected (polarized η S β f 0 (n+1)) 1 A F)
    rw [sub_add_cancel] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)).trans ?_
    rw [add_mul]
    exact add_le_add he hF
  have hrev := (norm_gibbs_le _ (correction η S (S.erase j) β) 1
    (polarized_herm η (S.erase j) β hh 0 (n+1))).trans (controlled_erase η S β j hβ).norm
  have hS (T : Finset (Fin n)) : ∀ i ∈ T, 0 ≤ i.val ∧ i.val+1 < n+1 := fun i _ => ⟨Nat.zero_le _, by omega⟩
  have hr (T U : Finset (Fin n)) := polarized_ratio η β hf (hS T) (hS U) 1
  simp only [mul_one] at hr
  rw [change_expectation (partition_ne_zero _ _ (polarized_herm η _ β hh _ _))
    (partition_ne_zero _ _ (polarized_herm η _ β hh _ _)) (hr (S.erase j) S) (hr S (S.erase j)), norm_mul, mul_right_comm]
  have hc := B.coeff_pos
  exact (mul_le_mul hfull hrev (norm_nonneg _) (by positivity)).trans_eq
    (by unfold Buffer.change; ring)

theorem change_right (j : Fin n) {A : Obs d (n+1)} (ha : Before a A)
    (hg : a + 3*t + 1 ≤ j.succ.val) :
    ‖gibbs (polarized η (S.erase j) β f 0 (n+1)) 1 A - gibbs (polarized η S β f 0 (n+1)) 1 A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  refine change_bound η S hf hh B hβ j A (by omega) ?_
  have hl := localCorrection_after η j (S.erase j) S β t
  refine (polarized_decay η S hf hh B (half_correction hβ) ha hl (by omega)
    (Or.inr (by omega : a + 2*t + 1 ≤ j.succ.val-t))).trans ?_
  have hh := (localCorrection_norm η j (S.erase j) S β
    (fun i hi => (erase_agrees S j i hi).symm) t).trans hβ
  have h := B.coeff_pos
  gcongr

theorem change_left (j : Fin n) {A : Obs d (n+1)} (ha : After b A)
    (hb : b ≤ n+1) (hg : j.succ.val + 3*t + 2 ≤ b) :
    ‖gibbs (polarized η (S.erase j) β f 0 (n+1)) 1 A - gibbs (polarized η S β f 0 (n+1)) 1 A‖ *
      B.q^t ≤ B.change * ‖A‖ := by
  refine change_bound η S hf hh B hβ j A (by omega) ?_
  have hl := localCorrection_before η j (S.erase j) S β t
  rw [connected_swap _ _ (commute_separate hl (ha.weaken (by omega))).symm]
  refine (polarized_decay η S hf hh B (half_correction hβ) hl ha hb
    (Or.inr (by omega : j.succ.val+t+1 + 2*t + 1 ≤ b))).trans ?_
  have hh := (localCorrection_norm η j (S.erase j) S β
    (fun i hi => (erase_agrees S j i hi).symm) t).trans hβ
  have h := B.coeff_pos
  rw [mul_right_comm B.coeff ‖A‖]
  gcongr

end Kpz.ThermalState
