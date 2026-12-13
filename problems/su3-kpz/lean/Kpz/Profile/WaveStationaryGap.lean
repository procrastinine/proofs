module

public import Kpz.Profile.WaveSchurHeights
public import Kpz.Profile.WavePainleveStationary

/-!
# A two-point separation using only the height functions

The first measurement fixes a short interval of possible dilations.
Inside this interval the second measurement can be bounded by the secant
of the unweighted height or by its slope bound, depending on which side
of the certified point it occupies.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Schur.Rectangle

open Painleve UniformColour UniformColour.Certificate ComplexKernel

def testPoint : ℝ := 805276134781629/1000000000000000

variable (hu : ∀ x ∈ Icc (0:ℝ) 1.8, ∀ y ∈ Icc (0:ℝ) 1.8,
    x ≤ y → colour y ≤ colour x + (y-x))
  (hc : ∀ x ∈ Icc (0:ℝ) 1.8, ∀ y ∈ Icc (0:ℝ) 1.8,
    x ≤ y → y*(colour x - colour 0) ≤ x*(colour y-colour 0))

include hu hc in
/-- This test only compares heights. It uses no regularity of the measured
function or of the stationary law. -/
theorem stationary_gap_of_close {g : ℝ → ℝ}
    (hg : ∀ x ∈ Icc (0:ℝ) 1.8, |g x - colour x| ≤ 0.00155)
    (b : ℝ) (hb : 0 < b) :
    0.0001467 < |g 0-b*stationaryHeight 0| +
      |g (b*testPoint)-b*stationaryHeight testPoint| := by
  have hp : 0 < testPoint := by norm_num [testPoint]
  have h₀ := abs_le.mp (KpzZero.height (stationaryHeight_spec le_rfl))
  have h₁ := abs_le.mp (KpzInner.height (stationaryHeight_spec hp.le))
  have hp₀ := mul_le_mul_of_nonneg_left h₀.2 hb.le
  have hm₀ := mul_le_mul_of_nonneg_left h₀.1 hb.le
  have hm₁ := mul_le_mul_of_nonneg_left h₁.1 hb.le
  have hh := abs_le.mp (hg 0 (by norm_num))
  have ha := le_abs_self (g 0-b*stationaryHeight 0)
  have hc' := neg_le_abs (g (b*testPoint)-b*stationaryHeight testPoint)
  by_cases hlow : b ≤ 2.161126
  · apply lt_add_of_lt_of_nonneg _ (abs_nonneg _)
    linarith only [hlow,origin.1,hh.1,hp₀,ha]
  by_cases hhigh : 1.8 < b*testPoint
  · apply lt_add_of_lt_of_nonneg _ (abs_nonneg _)
    unfold testPoint at hhigh
    linarith only [hhigh,origin.2,hh.2,hm₀,neg_le_abs (g 0-b*stationaryHeight 0)]
  have hx : b*testPoint ∈ Icc (0:ℝ) 1.8 := ⟨(mul_pos hb hp).le,le_of_not_gt hhigh⟩
  let w : ℝ := 2*(871339656924003/1000000000000000)
  have hw : w ∈ Icc (0:ℝ) 1.8 := by norm_num [w]
  have hd : colour w ≤ 1.9384516161965 := by
    have ht := colour_integral hw
    unfold w at ht ⊢
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
    linarith only [(abs_le.mp (ColourInner.height ht)).2]
  have hj := (abs_le.mp (hg _ hx)).2
  rcases le_total (b*testPoint) w with hleft|hright
  · have hs : colour w - colour 0 ≤ 0.398054119*w := by
      unfold w at hd ⊢
      linarith only [hd,origin.1]
    have hk := (hc _ hx w hw hleft).trans (mul_le_mul_of_nonneg_left hs hx.1)
    unfold w testPoint at hk
    unfold testPoint at hc' hm₁ hj ⊢
    linarith only [hh.1,hp₀,ha,hc',hm₁,hj,hk,hlow]
  have hk := hu w hw _ hx hright
  apply lt_add_of_nonneg_of_lt (abs_nonneg _) _
  unfold w testPoint at hk
  unfold w at hd
  unfold testPoint at hc' hm₁ hj ⊢
  linarith only [hc',hm₁,hj,hk,hd,hlow]

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)} {d : ℕ}

theorem stationary_gap (he : Effective D measurement) (hd : Large d)
    (hu : ∀ x ∈ Icc (0:ℝ) 1.8, ∀ y ∈ Icc (0:ℝ) 1.8,
      x ≤ y → colour y ≤ colour x + (y-x))
    (hc : ∀ x ∈ Icc (0:ℝ) 1.8, ∀ y ∈ Icc (0:ℝ) 1.8,
      x ≤ y → y*(colour x - colour 0) ≤ x*(colour y-colour 0))
    (b : ℝ) (hb : 0 < b) :
    0.0001467 < |(D d).limitNorm 0 ^2-b*stationaryHeight 0| +
      |(D d).limitNorm (b*testPoint)^2-b*stationaryHeight testPoint| := by
  refine stationary_gap_of_close hu hc (g:=fun x => (D d).limitNorm x^2) ?_ b hb
  intro x hx
  apply he.root hd hx (colour_limit hx) (colour_nonneg hx)
  linarith only [hu 0 (by norm_num) x hx hx.1,hx.2,origin.2]

end Kpz.Profile.Schur.Rectangle
