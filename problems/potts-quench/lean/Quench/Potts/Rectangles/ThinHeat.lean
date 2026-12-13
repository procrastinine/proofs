module

public import Quench.Potts.Rectangles.UniformGibbs

/-!
# A thin torus from a single thermal aspect ratio

The monotonicity of the free energy density controls all aspect
ratios once the partition sum is bounded at unit aspect. An interval
shorter than one lattice spacing only needs the finite dimension.
The exponential bound gives a uniform estimate on the number of low
quantum levels.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real Spatial

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m : ℕ} {l β a t K : ℝ} {P : Bulk l}

theorem Spatial.log_density (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (e : ℝ) (hβ : 0 ≤ β) (hm : 0 < m) (hn : m ≤ n) :
    log (ring C e β n) / n ≤ log (ring C e β m) / m := by
  have hn' := hm.trans_le hn
  have h := (ringAction C hβ).density_mono (show m-1 ≤ n-1 by omega)
  dsimp only at h
  rw [show m-1+1=m by omega,show n-1+1=n by omega] at h
  change freeAction C β m / m ≤ freeAction C β n / n at h
  rw [log_ring,log_ring,sub_div,sub_div,← mul_assoc,← mul_assoc β,
    mul_right_comm β (n:ℝ),mul_right_comm β (m:ℝ),mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_right₀ _ (by positivity)]
  exact sub_le_sub_left h _

variable (D : Calibrated C P)
include D

theorem Calibrated.thin_of_unit {U : ℝ}
    (h : ∀ m : ℕ, heatSize C l m m ≤ U) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 →
      heatSize C l n (a*n) ≤ exp (B/a) := by
  let W := exp (2 * penalty C) * U
  let B := 1 + max |log (q C)| (2 * log W)
  have hb : 0 < B := by
    have hx : 0 ≤ max |log (q C)| (2 * log W) := (abs_nonneg _).trans (le_max_left _ _)
    unfold B
    positivity
  refine ⟨B,hb, fun n a ha ha' => ?_⟩
  let t := a*n
  have ht : 0 ≤ t := mul_nonneg ha.le (Nat.cast_nonneg _)
  rcases lt_or_ge t 1 with h₁|h₁
  · refine (heatSize_mono D.ang D.acute n ht).trans ?_
    have hq : 1 ≤ q C := Inversion.one_le_q
    have hB : log (q C) ≤ B :=
      (le_abs_self _).trans ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))
    rw [heatSize_zero, ← log_le_log_iff (pow_pos (zero_lt_one.trans_le hq) _) (exp_pos _),
      log_pow,log_exp,le_div_iff₀ ha,mul_right_comm,mul_comm (n:ℝ) a]
    exact (mul_le_of_le_one_left (log_nonneg hq) h₁.le).trans hB
  let m := ⌊t⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr h₁
  have hmt : (m:ℝ) ≤ t := Nat.floor_le ht
  have hmn : m ≤ n := Nat.cast_le.mp (hmt.trans (mul_le_of_le_one_left
    (Nat.cast_nonneg _) ha'))
  have hn := hm.trans_le hmn
  have ht' : t ≤ 2*m := by
    have he : t < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hL := D.partition_le hm ht ht'
  have hU : ring C (bulkEnergy C) (t/velocity l) m ≤ W :=
    hL.trans (mul_le_mul_of_nonneg_left
      ((heatSize_mono D.ang D.acute m hmt).trans (h m)) (exp_pos _).le)
  refine (D.heatSize_le hn ht).trans ?_
  rw [← log_le_log_iff (ring_pos _ _ _ _) (exp_pos _),log_exp,le_div_iff₀ ha]
  have hd := log_density C (bulkEnergy C) (div_nonneg ht
    (velocity_pos D.ang D.acute).le) hm hmn
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hd
  have hB : 2 * log W ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have htB : t * (B/2) ≤ m*B :=
    (mul_le_mul_of_nonneg_right ht' (by positivity)).trans_eq (by ring)
  have hW := Real.log_le_log (ring_pos _ _ _ _) hU
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < m by positivity)).mp
  have he := mul_le_mul_of_nonneg_right hd ha.le
  have he' := mul_le_mul_of_nonneg_left (show log (ring C (bulkEnergy C) (t/velocity l) m) ≤
    B/2 by linarith) ht
  unfold t at *
  linarith

theorem BoundedHeat.thin (H : BoundedHeat C l) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (a : ℝ), 0 < a → a ≤ 1 →
      heatSize C l n (a*n) ≤ exp (B/a) := by
  obtain ⟨U,_,h⟩ := H 1 one_pos
  exact D.thin_of_unit (fun m => h m m (by simp))

end Quench.Potts
