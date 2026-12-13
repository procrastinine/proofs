import Kpz.Profile.ScatterSampleMatch

/-!
# A uniform centered difference estimate

It is enough to control the oscillation of the second derivative
around a proposed value on the interval of the difference. Two
applications of the mean value bound preserve the factor of the
mesh squared before division.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter

def secondDifference (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) + f (x - h) - 2 * f x) / h ^ 2

lemma secondDifference_bound {f g k : ℝ → ℝ} {x h A B : ℝ} (hh : 0 < h) (hb : 0 ≤ B)
    (hf : ∀ y ∈ Icc (x - h) (x + h), HasDerivAt f (g y) y)
    (hg : ∀ y ∈ Icc (x - h) (x + h), HasDerivAt g (k y) y)
    (hk : ∀ y ∈ Icc (x - h) (x + h), |k y - A| ≤ B) :
    |secondDifference f x h - A| ≤ 2 * B := by
  let r (t : ℝ) := f (x + t) + f (x - t) - 2 * f x - A * t ^ 2
  let p (t : ℝ) := g (x + t) - g (x - t) - 2 * A * t
  let q (t : ℝ) := k (x + t) - A + (k (x - t) - A)
  have ha (t : ℝ) (ht : t ∈ Icc 0 h) : x + t ∈ Icc (x - h) (x + h) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs (t : ℝ) (ht : t ∈ Icc 0 h) : x - t ∈ Icc (x - h) (x + h) :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hr (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt r (p t) (Icc 0 h) t := by
    have hu := (hf _ (ha t ht)).comp t ((hasDerivAt_id' t).const_add x)
    have hv := (hf _ (hs t ht)).comp t ((hasDerivAt_id' t).const_sub x)
    have hw := (((hu.add hv).sub_const (2 * f x)).sub
      (((hasDerivAt_id' t).pow 2).const_mul A))
    refine (hw.congr_deriv ?_).hasDerivWithinAt
    simp [p]
    ring
  have hp (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt p (q t) (Icc 0 h) t := by
    have hu := (hg _ (ha t ht)).comp t ((hasDerivAt_id' t).const_add x)
    have hv := (hg _ (hs t ht)).comp t ((hasDerivAt_id' t).const_sub x)
    have hw := (hu.sub hv).sub ((hasDerivAt_id' t).const_mul (2 * A))
    refine (hw.congr_deriv ?_).hasDerivWithinAt
    simp [q]
    ring
  have hq (t : ℝ) (ht : t ∈ Ico 0 h) : ‖q t‖ ≤ 2 * B := by
    rw [Real.norm_eq_abs, two_mul]
    have h' : t ∈ Icc 0 h := ⟨ht.1, ht.2.le⟩
    exact (abs_add_le _ _).trans (add_le_add (hk _ (ha t h')) (hk _ (hs t h')))
  have hpb (t : ℝ) (ht : t ∈ Ico 0 h) : ‖p t‖ ≤ 2 * B * h := by
    have e := norm_image_sub_le_of_norm_deriv_le_segment' hp hq t ⟨ht.1, ht.2.le⟩
    rw [show p 0 = 0 by simp [p], sub_zero, sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
  have e := norm_image_sub_le_of_norm_deriv_le_segment' hr hpb h ⟨hh.le, le_rfl⟩
  have h₀ : r 0 = 0 := by simp [r, two_mul]
  rw [h₀, sub_zero, sub_zero, Real.norm_eq_abs] at e
  rw [secondDifference, div_sub' (by positivity), mul_comm (h ^ 2) A, abs_div,
    abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  simp only [r] at e
  linarith

end Kpz.Profile.Scatter
