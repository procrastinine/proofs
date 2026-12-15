module

public import Kpz.Profile.WaveAdjacentSpinPrices

/-!
# Turning paired height estimates into absolute errors

We keep the finite and infinite colour square roots separate. This
allows the reference height at each of the three sampling points to
determine its own error bound.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Adjacent.Spin

open UniformColour.Certificate

variable {d r f s t v w : ℝ}

def delta (d : ℝ) := 0.0000021 * zeta d

def phase (d r : ℝ) := phase₃ d r + 0.0000005 * zeta d

def offset (d r : ℝ) :=
  delta d + 2 * (4 * phase₁ d r ^ 2 + 6 * phase₁ d r * phase₂ d r + 7 * (0.0000002 * zeta d)) +
    phase d r ^ 2 + phase₃ d r ^ 2

/-- The comparison of two heights obtained from the three common
rectangles. Here v denotes the finite colour height and w its limit. -/
def Paired (d r v w : ℝ) : Prop :=
  |v-w| ≤ offset d r + 2*phase d r * √(v + delta d) + 2*phase₃ d r * √w

private lemma positive (hd : Threshold 200 d) (hr : 0 ≤ r) :
    0 ≤ phase₁ d r ∧ 0 ≤ phase₂ d r ∧ 0 ≤ phase₃ d r ∧ 0 ≤ phase d r := by
  have hp := hd.positive
  have hz := (scale_bounds hd).1
  have hl := Real.log_nonneg hd.one
  have h₁ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 218)
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 241)
  have h₃ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 113)
  unfold phase phase₁ phase₂ phase₃
  refine ⟨?_,?_,?_,?_⟩ <;> positivity

private lemma PhaseBounds.evaluate (h : PhaseBounds d r f s t)
    (hd : Threshold 200 d) (hr : 0 ≤ r) {a b : ℝ}
    (hc : 0.0000021 + 2 * (4*f^2 + 6*f*s + 7 * 0.0000002) + (t+0.0000005)^2 + t^2 ≤ a)
    (hb : 2*t + 0.0000005 ≤ b) :
    offset d r ≤ a*zeta d ∧ phase d r + phase₃ d r ≤ b*zeta d := by
  obtain ⟨hz,hu⟩ := scale_bounds hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := positive hd hr
  have hsq := pow_le_pow_left₀ h₁ h.first 2
  have hmul := mul_le_mul h.first h.second h₂ (h₁.trans h.first)
  rw [mul_pow,Real.sq_sqrt hz.le] at hsq
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hz.le] at hmul
  have hphase : phase d r ≤ (t + 0.0000005) * zeta d := by
    unfold phase
    rw [add_mul]
    exact add_le_add_left h.third _
  have hstep {p q : ℝ} (hn : 0 ≤ p) (hp : p ≤ q*zeta d) : p^2 ≤ q^2*zeta d := by
    refine (pow_le_pow_left₀ hn hp 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hz.le hu (by decide)) (sq_nonneg _)
  constructor
  · unfold offset delta
    linarith only [hsq,hmul,hstep h₃ h.third,hstep h₄ hphase,
      mul_le_mul_of_nonneg_right hc hz.le]
  · linarith only [hphase,h.third,mul_le_mul_of_nonneg_right hb hz.le]

theorem narrow_bounds (hd : Threshold 200 d) :
    offset d (3/64) ≤ 0.000443*zeta d ∧
    phase d (3/64) + phase₃ d (3/64) ≤ 0.0001085*zeta d :=
  (narrow hd).evaluate hd (by norm_num) (by norm_num) (by norm_num)

theorem wide_bounds (hd : Threshold 200 d) :
    offset d (7/160) ≤ 0.001299*zeta d ∧
    phase d (7/160) + phase₃ d (7/160) ≤ 0.0002685*zeta d :=
  (wide hd).evaluate hd (by norm_num) (by norm_num) (by norm_num)

/-- If R is above the reference root by enough to pay for the comparison,
the paired estimate prevents the other root from exceeding R. -/
private lemma Paired.absorb (h : Paired d r v w) (hd : Threshold 200 d)
    (hr : 0 ≤ r) {a b R e : ℝ}
    (hb : offset d r ≤ a*zeta d ∧ phase d r + phase₃ d r ≤ b*zeta d)
    (hR : 0 ≤ R) (hs : b ≤ R) (he : a+2*b*R ≤ e) (he₀ : 0 ≤ e)
    (hw : w+e+0.0000021 ≤ R^2) : |v-w| ≤ e*zeta d := by
  obtain ⟨hz,hu⟩ := scale_bounds hd
  obtain ⟨_,_,h₃,h₄⟩ := positive hd hr
  have hq : √w ≤ R := Real.sqrt_le_iff.mpr ⟨hR,by linarith only [hw,he₀]⟩
  have hb₀ : 0 ≤ b := nonneg_of_mul_nonneg_left ((add_nonneg h₄ h₃).trans hb.2) hz
  have hp : phase d r ≤ R := by
    linarith only [h₃,hb.2,hs,mul_le_mul_of_nonneg_left hu hb₀]
  have hh : |v-w| ≤ e*zeta d + 2*phase d r * (√(v+delta d)-R) := by
    unfold Paired at h
    linarith only [h,hb.1,mul_le_mul_of_nonneg_right hb.2 hR,
      mul_le_mul_of_nonneg_left hq h₃,mul_le_mul_of_nonneg_right he hz.le]
  have hl : √(v+delta d) ≤ R := by
    by_contra! hbig
    have hv : R^2 < v+delta d := by
      by_contra! hfalse
      exact hbig.not_ge (Real.sqrt_le_iff.mpr ⟨hR,hfalse⟩)
    have hnear := Real.sq_sqrt ((sq_nonneg R).trans hv.le)
    have hsep := mul_pos (sub_pos.mpr hbig)
      (show 0 < √(v+delta d)+R-2*phase d r by linarith only [hp,hbig])
    have hδ : delta d ≤ 0.0000021 := by
      unfold delta
      linarith only [hu]
    linarith only [hh,hnear,hsep,hw,hδ,le_abs_self (v-w),mul_le_mul_of_nonneg_left hu he₀]
  exact hh.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr hl)))

theorem Paired.origin (h : Paired d (3/64) v w) (hd : Threshold 200 d) (hw : w ≤ 1.245) :
    |v-w| ≤ 0.00070*zeta d :=
  h.absorb hd (by norm_num) (narrow_bounds hd) (R := 1.15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hw])

theorem Paired.inner (h : Paired d (3/64) v w) (hd : Threshold 200 d) (hw : w ≤ 2) :
    |v-w| ≤ 0.00076*zeta d :=
  h.absorb hd (by norm_num) (narrow_bounds hd) (R := 1.45)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hw])

theorem Paired.outer (h : Paired d (7/160) v w) (hd : Threshold 200 d) (hw : w ≤ 3.52) :
    |v-w| ≤ 0.00235*zeta d :=
  h.absorb hd (by norm_num) (wide_bounds hd) (R := 1.9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hw])

theorem Paired.extended (h : Paired d (3/64) v w) (hd : Threshold 200 d) (hw : w ≤ 6.245) :
    |v-w| ≤ 0.001*zeta d :=
  h.absorb hd (by norm_num) (narrow_bounds hd) (R := 2.53)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hw])

end Kpz.Profile.Adjacent.Spin
