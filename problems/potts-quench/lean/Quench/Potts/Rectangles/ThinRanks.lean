module

public import Quench.Potts.Rectangles.ThinHeat

/-!
# A uniform bound on the number of levels below a scaled energy

A short-time trace bounds the number of orthogonal states with a
given energy ceiling. Optimizing the time gives exponential growth
in the square root of the scaled energy, uniformly in system size.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {l δ K : ℝ} {P : Bulk l}

namespace RowSpectrum

variable (S : RowSpectrum C n)

/-- Energy above the true vacuum, scaled in units of 2π times the
microscopic velocity divided by the circumference. -/
def conformalEnergy (l : ℝ) (i : Fin n → C) :=
  n * (S.line i).gap (ringVacuum C n) l / (2*π)

theorem conformalEnergy_nonneg (hl : 0 ≤ l) (hl' : l < π/2) (i : Fin n → C) :
    0 ≤ S.conformalEnergy l i :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    ((S.line i).gap_nonneg _ hl hl')) (by positivity)

def below (l K : ℝ) := univ.filter fun i => S.conformalEnergy l i ≤ K

@[simp] theorem mem_below {i : Fin n → C} : i ∈ S.below l K ↔ S.conformalEnergy l i ≤ K :=
  by simp [below]

theorem level_sum (l δ : ℝ) :
    heatSize C l n (δ/(2*π)*n) =
      ∑ i, exp (-(δ*S.conformalEnergy l i)) := by
  rw [heatSize,S.heat_trace]
  refine sum_congr rfl fun i _ => ?_
  rw [conformalEnergy]
  congr 2
  ring

theorem level_count (l K : ℝ) (hδ : 0 < δ) :
    (S.below l K).card ≤ heatSize C l n (δ/(2*π)*n) * exp (δ*K) := by
  have he : (∑ _i ∈ S.below l K, (1:ℝ)) = (S.below l K).card := by simp
  rw [← he,S.level_sum,Finset.sum_mul]
  refine le_trans (sum_le_sum (g := fun i => exp (-(δ*S.conformalEnergy l i))*exp (δ*K))
    (fun i hi => ?_)) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      (mul_pos (exp_pos _) (exp_pos _)).le))
  rw [← exp_add, one_le_exp_iff,neg_add_eq_sub,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (S.mem_below.mp hi) hδ.le

end RowSpectrum

variable (D : Calibrated C P)
include D

theorem BoundedHeat.count (H : BoundedHeat C l) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (S : RowSpectrum C n) (K δ : ℝ),
      0 < δ → δ ≤ 1 → (S.below l K).card ≤ exp (B/δ + δ*K) := by
  obtain ⟨U,hu,h⟩ := H.thin D
  refine ⟨U * (2*π),by positivity, fun {n} S K δ hd hd' => ?_⟩
  refine (S.level_count l K hd).trans ?_
  rw [exp_add,← div_div_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (h n _ (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [pi_gt_three]))) (exp_pos _).le

theorem BoundedHeat.count_sqrt (H : BoundedHeat C l) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (S : RowSpectrum C n) (K : ℝ), 1 ≤ K →
      (S.below l K).card ≤ exp (B*√K) := by
  obtain ⟨U,hu,h⟩ := H.count D
  refine ⟨U+1,by positivity, fun {n} S K hk => ?_⟩
  have hp := zero_lt_one.trans_le hk
  have he : 1 ≤ √K := by simpa using sqrt_le_sqrt hk
  refine (h S K (1/√K) (by positivity) ((div_le_one (by positivity)).mpr he)).trans_eq ?_
  rw [one_div,div_inv_eq_mul,inv_mul_eq_div,show K / √K = √K by
    rw [div_eq_iff (by positivity),mul_self_sqrt hp.le]]
  congr 1
  ring

end Quench.Potts
