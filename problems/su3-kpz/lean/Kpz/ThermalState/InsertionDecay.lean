import Kpz.ThermalState.OrdinaryApprox

/-!
# Clustering with a positive left observable

Truncating the correction halfway through a gap leaves a midpoint
correlation with half the original separation. Its decay and the
truncation error are both exponential in the original separation.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

namespace Buffer

variable {p b k t : ℕ} {H : ℕ → Obs d n} {A W : Obs d n} {β M : ℝ}
  (B : Buffer M) (U : Cuts H β M) (C : LocalCut p (H k) (H p) β M)

/-- The prefactor in a correlation estimate for one transferred test. -/
def single := (4 * B.amplitude + 8) * M^4

theorem single_pos : 0 < B.single := by
  have hh := B.amplitude_pos
  have hm := one_pos.trans_le B.one_le
  unfold single
  positivity

theorem power_le_two (r : ℕ) : B.q^r * (1/2)^r ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg B.qpos.le (by norm_num)) (by linarith [B.small_rate])

include U

theorem insert_decay (hw : After b W) (hb : b ≤ n) (hg : p + 2*t ≤ b) (ha : Before p A) :
    ‖midCov (H p) β (C.insert A) W‖ * B.q^t ≤ B.single * ‖A‖^2 * ‖W‖ := by
  have hp := B.qpos
  have hq := B.amplitude_pos
  have h₁ := B.midCov_decay U hw hb (Nat.le_add_right _ _) (C.localInsert_before ha t)
  have h₂ := norm_midCov _ β (U.herm p) (C.localInsert A t - C.insert A) W
  have h₃ : ‖midCov (H p) β (C.localInsert A t) W‖ * B.q^t ≤
      4 * B.amplitude * (M^4 * ‖A‖^2) * ‖W‖ := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ B.rate.le (by omega : t ≤ b-(p+t))) (norm_nonneg _)).trans
      (h₁.trans ?_)
    have he := C.localInsert_norm ha t
    gcongr
  have h₄ : ‖midCov (H p) β (C.localInsert A t - C.insert A) W‖ * B.q^t ≤
      8 * M^4 * ‖A‖^2 * ‖W‖ := by
    have he := C.localInsert_error ha t
    calc
      _ ≤ 2 * ‖C.localInsert A t - C.insert A‖ * ‖W‖ * B.q^t := by gcongr
      _ ≤ 2 * (4 * M^4 * (1/2)^t * ‖A‖^2) * ‖W‖ * B.q^t := by gcongr
      _ = 8 * M^4 * ‖A‖^2 * ‖W‖ * (B.q^t * (1/2)^t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (B.power_le_two t)
  rw [midCov_sub] at h₄
  refine (mul_le_mul_of_nonneg_right
    (show ‖midCov (H p) β (C.insert A) W‖ ≤
        ‖midCov (H p) β (C.localInsert A t) W‖ +
        ‖midCov (H p) β (C.localInsert A t) W - midCov (H p) β (C.insert A) W‖ from
      by simpa only [sub_sub_cancel] using (norm_sub_le (midCov (H p) β (C.localInsert A t) W)
        (midCov (H p) β (C.localInsert A t) W - midCov (H p) β (C.insert A) W)))
    (pow_nonneg hp.le _)).trans ?_
  rw [add_mul]
  exact (add_le_add h₃ h₄).trans_eq (by unfold single; ring)

theorem square_decay (hw : After b W) (hb : b ≤ n) (hg : p + 2*t ≤ b)
    (hk : k < p) (hp : p < n) (ha : Before p A) :
    ‖connected (H k) β (A * Aᴴ) W‖ * B.q^t ≤ 2 * B.single * ‖A‖^2 * ‖W‖ := by
  obtain ⟨D⟩ := U.cut k p hk hp
  have h₁ := B.insert_decay U D hw hb hg ha
  have h₂ := B.insert_decay U D hw hb hg Avoid.one
  rw [norm_one, one_pow, mul_one] at h₂
  have h₃ : ‖gibbs (H k) β (A * Aᴴ)‖ ≤ ‖A‖^2 :=
    (norm_gibbs_le _ _ _ (U.herm k)).trans ((norm_mul_le _ _).trans_eq
      (by rw [Matrix.l2_opNorm_conjTranspose, sq]))
  rw [D.cut.connected_ordinary ha (hw.weaken (by omega))]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul, norm_mul, mul_assoc ‖gibbs _ _ _‖]
  exact (add_le_add h₁ (mul_le_mul h₃ h₂
    (mul_nonneg (norm_nonneg _) (pow_nonneg B.qpos.le _)) (sq_nonneg _))).trans_eq (by ring)

end Buffer
end Kpz.ThermalState
