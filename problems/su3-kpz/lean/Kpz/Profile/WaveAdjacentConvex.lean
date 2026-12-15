module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Bounding the signal from adjacent intervals by finitely many heights

For the height B of a displacement law, the signal for intervals of
length y is the second difference B(2y) - 2B(y) + B(0), divided by 2y.
Convexity gives an upper bound for the first term from the endpoints
of an interval. To bound the middle term from below, extend the two
nearby secants at the midpoint in opposite directions.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Adjacent

def ratio (B : ℝ → ℝ) (y : ℝ) := (B (2*y) - 2*B y + B 0) / (2*y)

variable {B : ℝ → ℝ} {a b y δ p : ℝ}

private lemma secant (h : ConvexOn ℝ univ B) (ha : a ≤ y) (hb : y ≤ b) :
    (b-a)*B y ≤ (b-y)*B a + (y-a)*B b := by
  rcases ha.eq_or_lt with rfl|hl
  · simp
  rcases hb.eq_or_lt with rfl|hr
  · simp
  exact h.secant_mono_aux1 trivial trivial hl hr

/-- A single secant from zero bounds the first interval when the height
has its minimum at zero. -/
theorem first (h : ConvexOn ℝ univ B) (hmin : B 0 ≤ B y) (hy : 0 < y)
    (hb : y ≤ b) (he : B (2*b) - B 0 ≤ 2*b*p) : ratio B y ≤ p := by
  have hu := secant h (by linarith : 0 ≤ 2*y) (by linarith : 2*y ≤ 2*b)
  rw [ratio,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (hy.trans_le hb)
  linarith only [hu,mul_le_mul_of_nonneg_left he hy.le,
    mul_le_mul_of_nonneg_left hmin (hy.le.trans hb)]

/-- If the two endpoint bounds hold using the outer secants at the
midpoint, the same ceiling holds throughout the interval. -/
theorem between (h : ConvexOn ℝ univ B) (hy : 0 < y) (hab : a < b)
    (hay : a ≤ y) (hyb : y ≤ b) (hd : 0 < δ)
    (hl : δ * (B (2*a) + B 0 - 2*B ((a+b)/2) - 2*a*p) ≤
      (b-a) * (B ((a+b)/2) - B ((a+b)/2 + δ)))
    (hr : δ * (B (2*b) + B 0 - 2*B ((a+b)/2) - 2*b*p) ≤
      (b-a) * (B ((a+b)/2) - B ((a+b)/2 - δ))) : ratio B y ≤ p := by
  let c := (a+b)/2
  have ht : (b-y)*(B c-B (c+δ)) + (y-a)*(B c-B (c-δ)) ≤ 2*δ*(B y-B c) := by
    have hm := secant h (by linarith : c-δ ≤ c) (by linarith : c ≤ c+δ)
    have hs : 2*B c ≤ B (c-δ) + B (c+δ) := by
      apply le_of_mul_le_mul_left _ hd
      linarith only [hm]
    rcases le_total y c with hl'|hr'
    · have he := secant h hl' (by linarith : c ≤ c+δ)
      have hw := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hay)
      unfold c at he hw ⊢
      linarith only [he,hw]
    · have he := secant h (by linarith : c-δ ≤ c) hr'
      have hw := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hyb)
      unfold c at he hw ⊢
      linarith only [he,hw]
  have hu := secant h (by linarith : 2*a ≤ 2*y) (by linarith : 2*y ≤ 2*b)
  have hw := sub_pos.mpr hab
  rw [ratio,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos hd hw)
  unfold c at ht
  linarith only [mul_le_mul_of_nonneg_left hu hd.le,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hyb),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hay),
    mul_le_mul_of_nonneg_left ht hw.le]

end Kpz.Profile.Adjacent
