import Kpz.Profile.ScatterCellDensities

/-!
# Sign by sign comparison

Taking the positive or negative part cannot increase the distance
between the two densities. Thus the same majorant can be used for
each orientation of a quantum or a classical mark.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

def part (s : Bool) (z : ℝ) := max (if s then z else -z) 0

lemma part_nonneg (s : Bool) (z : ℝ) : 0 ≤ part s z := le_max_right _ _

lemma part_le (s : Bool) (z : ℝ) : part s z ≤ |z| := by
  cases s
  · exact max_le (neg_le_abs _) (abs_nonneg _)
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma part_zero (s : Bool) : part s 0 = 0 := by simp [part]

lemma part_lipschitz (s : Bool) (x y : ℝ) : |part s x - part s y| ≤ |x - y| := by
  have h : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := by
    intro u v
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
    exact (LipschitzWith.id.max_const 0).dist_le_mul u v |>.trans_eq (by simp)
  cases s
  · exact (h (-x) (-y)).trans_eq (by rw [neg_sub_neg, abs_sub_comm])
  exact h x y

lemma part_sum (f : Bool → ℝ) (x : ℝ) :
    ∑ s : Bool, part s x * f s = |x| * f (decide (0 ≤ x)) := by
  by_cases h : 0 ≤ x
  · simp [part, h, abs_of_nonneg h]
  have hx := lt_of_not_ge h
  simp [part, h, abs_of_neg hx, max_eq_right hx.le,
    max_eq_left (neg_nonneg.mpr hx.le)]

lemma measurable_part (s : Bool) : Measurable (part s) := by
  unfold part
  split_ifs <;> fun_prop

variable {C : Cutoff} {d a : ℕ} {ε N B : ℝ}

theorem signed_comparison (b : ∀ j, Bounds (weighted C d a j) B) (hd : 1 ≤ d)
    (ha : 1 ≤ a) (he : 0 < ε) (hu : ε < 1/4) (hn : 0 < N) (hm : 4 ≤ ε * N)
    (x t r v : ℝ) (s : Bool) :
    part s (quantum C d a ε N x t r v) ≤ envelope B ε x t r v ∧
    part s (classical C d ε x t r v) ≤ envelope B ε x t r v ∧
    |part s (quantum C d a ε N x t r v) - part s (classical C d ε x t r v)| ≤
      envelope B ε x t r v / N := by
  have hb := (b 0).positive
  by_cases hr : r ∈ band ε N
  · rw [envelope, Set.indicator_of_mem (in_slab hn hm hr)]
    have h := majorize hb he x t v
    refine ⟨(part_le _ _).trans ((combination x t
      ((b 0).coarse_scaled he hu hn hm r v) ((b 1).coarse_scaled he hu hn hm r v)).trans h),
      (part_le _ _).trans ((combination x t ((b 0).coarse_classical hd ha he hu r v)
        ((b 1).coarse_classical hd ha he hu r v)).trans h),
      (part_lipschitz _ _ _).trans ?_⟩
    unfold quantum classical
    rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine (combination x t ((b 0).coarse_error hd ha he hu hn hm r v)
      ((b 1).coarse_error hd ha he hu hn hm r v)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hn.le
  obtain ⟨hq,hc⟩ := off_support C d a he hn hm hr x t v
  rw [hq, hc, part_zero, sub_zero, abs_zero]
  have h := envelope_nonneg hb ε x t r v
  exact ⟨h, h, div_nonneg h hn.le⟩

end Kpz.Profile.Scatter.Cell
