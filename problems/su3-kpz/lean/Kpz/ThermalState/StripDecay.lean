import Kpz.ThermalState.Triple

/-!
# A thermal translate in a separated product

For a single-site spin we replace imaginary-time evolution by evolution
on a smaller neighbourhood. Subtracting its mean keeps it centred.
The discarded part and the separated local product then obey bounds
on the same exponential scale.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {i j k t : ℕ} {u M β : ℝ} {η : Bond d} {q : One d}

omit [NeZero d] in
theorem gibbs_imaginary (H A : Obs d n) (β v : ℝ) :
    gibbs H β (imaginary H v A) = gibbs H β A := by
  rw [imaginary, Matrix.mul_assoc,
    gibbs_cycle H _ _ β (commute_weight H (-v) (Commute.refl H)).symm,
    Matrix.mul_assoc, weight_mul_neg, Matrix.mul_one]

omit [NeZero d] in
theorem centered_diff (H A D : Obs d n) (β : ℝ) (hz : gibbs H β A = 0) :
    A - centered H β D = centered H β (A-D) := by
  rw [centered, centered, gibbs_sub, hz, zero_sub, neg_smul]
  abel

theorem around_local_spin (η : Bond d) (i : Fin (n+1)) (q : One d) (v : ℝ) (t : ℕ) :
    Around t i.val (imaginary (nearH η i t) v (loc i q)) := by
  refine ⟨i.isLt, Avoid.evolved ?_ (around_loc t i q).before _,
    Avoid.evolved ?_ (around_loc t i q).after _⟩
  all_goals intro j hj; exact nearH_away η i (by unfold offset; omega)

theorem scaled_correction (hβ : correctionBound η β ≤ M) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    correctionBound η (u*β) ≤ M := by
  refine (correctionBound_mono η ?_).trans hβ
  rw [abs_mul, abs_of_nonneg hu.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hu.2

variable {A D E : Obs d (n+1)} (B : Buffer M) (hβ : correctionBound η β ≤ M)
include hβ

theorem centered_pair (ha : Around t i A) (hd : Around t j D)
    (hg : t = 0 ∨ i+4*t+3 ≤ j ∨ j+4*t+3 ≤ i)
    (hz : gibbs (η.HZ 0 (n+1)) β A = 0) :
    ‖gibbs (η.HZ 0 (n+1)) β (A*D)‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D‖ := by
  have hh : ‖connected (η.HZ 0 (n+1)) β A D‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖D‖ := by
    rcases hg with h|h|h
    · rw [h, pow_zero, mul_one]
      have := B.two_le
      exact (norm_connected _ β (herm_HZ η n) _ _).trans (by gcongr)
    · exact two_block B hβ ha.before hd.after (by have := hd.inside; omega) (by omega)
    · rw [connected_swap _ _ (commute_separate hd.before (ha.after.weaken (by omega))).symm,
        mul_right_comm B.coeff]
      exact two_block B hβ hd.before ha.after (by have := ha.inside; omega) (by omega)
  rwa [connected, hz, zero_mul, sub_zero] at hh

theorem localize_spin (hz : ZeroSpin η β q) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (n+1)) (ht : t ≤ n) :
    ∃ A : Obs d (n+1), Around t i.val A ∧ gibbs (η.HZ 0 (n+1)) β A = 0 ∧
      ‖A‖ ≤ 2 * M * ‖q‖ ∧
      ‖imaginary (η.HZ 0 (n+1)) (u*β) (loc i q) - A‖ * B.q^t ≤ M*‖q‖ := by
  let H := η.HZ 0 (n+1)
  let X := imaginary H (u*β) (loc i q)
  let Y := imaginary (nearH η i t) (u*β) (loc i q)
  let A := centered H β Y
  refine ⟨A, (around_local_spin η i q (u*β) t).center H β, zero_center _ _ _, ?_⟩
  have he : gibbs H β X = 0 := (gibbs_imaginary _ _ _ _).trans (hz _ i)
  have hh := scaled_correction hβ hu
  have hc : ‖X‖ ≤ M*‖q‖ :=
    (norm_imaginary_loc η i (u*β) q).trans
      ((show 2 * (‖q‖ * localityFactor η (u*β)) =
        correctionBound η (u*β) * ‖q‖ by unfold correctionBound; ring).trans_le
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  have hd : ‖X-A‖ * B.q^t ≤ M*‖q‖ := by
    rw [show X-A = centered H β (X-Y) from centered_diff H X Y β he]
    have hp := B.qpos
    have hm := one_pos.trans_le B.one_le
    calc
      _ ≤ 2 * ‖X-Y‖ * B.q^t := mul_le_mul_of_nonneg_right
        (norm_centered_le _ _ (herm_HZ η n) _) (pow_nonneg hp.le _)
      _ ≤ 2 * (‖q‖ * localityFactor η (u*β) * (1/2)^t) * B.q^t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_imaginary_loc_trunc η i _ _ ht) (by norm_num)) (pow_nonneg hp.le _)
      _ = correctionBound η (u*β) * ‖q‖ * (B.q^t * (1/2)^t) := by unfold correctionBound; ring
      _ ≤ M*‖q‖ * (B.q^t * (1/2)^t) := by gcongr
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (B.power_le_two _)
  refine ⟨?_,hd⟩
  have hd' : ‖X-A‖ ≤ M*‖q‖ :=
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ B.rate.le)).trans hd
  have h := norm_sub_le X (X-A)
  rw [sub_sub_cancel] at h
  exact (h.trans (add_le_add hc hd')).trans_eq (by ring)

theorem strip_transfer (hz : ZeroSpin η β q) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (n+1)) (ht : t ≤ n) (X : Obs d (n+1)) {K : ℝ} (hK : 0 ≤ K)
    (hX : ∀ A : Obs d (n+1), Around t i.val A → gibbs (η.HZ 0 (n+1)) β A = 0 →
      ‖gibbs (η.HZ 0 (n+1)) β (A * X)‖ * B.q^t ≤ K * ‖A‖) :
    ‖strip (η.HZ 0 (n+1)) β (loc i q) X u‖ * B.q^t ≤ (2*K + ‖X‖) * M * ‖q‖ := by
  obtain ⟨A,ha,he,hc,hd⟩ := localize_spin B hβ hz hu i ht
  let H := η.HZ 0 (n+1)
  let Y := imaginary H (u*β) (loc i q)
  have h₁ := (hX A ha he).trans (mul_le_mul_of_nonneg_left hc hK)
  have h₂ : ‖gibbs H β ((Y-A)*X)‖ * B.q^t ≤ M*‖q‖ * ‖X‖ := by
    refine (mul_le_mul_of_nonneg_right ((norm_gibbs_le _ _ _ (herm_HZ η n)).trans
      (norm_mul_le _ _)) (pow_nonneg B.qpos.le _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have h := norm_add_le (gibbs H β (A*X)) (gibbs H β ((Y-A)*X))
  rw [Matrix.sub_mul, gibbs_sub, add_sub_cancel] at h
  rw [Matrix.sub_mul, gibbs_sub] at h₂
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg B.qpos.le _)).trans ?_
  rw [add_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Kpz.ThermalState
