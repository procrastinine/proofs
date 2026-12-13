module

public import Kpz.Profile.WaveUniformRatio

/-!
# Two measurements suffice to rule out every dilation

Suppose the reference heights are C and W. The measurement at the origin
determines which dilation of W could agree with C there. A lower bound
for the discrepancy at a second point survives a perturbation of both
measurements, since changing the width costs at most the change in the
height at the origin.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.UniformColour.Certificate

variable {V C W : ℝ → ℝ}

/-- Both points are fixed independently of the width being tested. -/
theorem width_gap (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (hc : normalized C ≤ 0.157275766) (hw : 0 < W 0)
    (hk : 0.159887609 ≤ normalized W)
    (hl : ∀ (a b x : ℝ), 0 < a → 0 < b → |a * W (x / a) - b * W (x / b)| ≤ |a-b| * W 0)
    (he : ∀ x ∈ Icc (0:ℝ) 1.8, |V x - C x| ≤ 0.00155)
    (a : ℝ) (hp : 0 < a) :
    0.000151 < |V 0 - a * W 0| + |V (7*C 0/5) - a * W (7*C 0/5 / a)| := by
  have h0 : 0 < C 0 := by linarith only [ha]
  let b := C 0 / W 0
  have hb₀ : 0 < b := div_pos h0 hw
  have hbw : b * W 0 = C 0 := div_mul_cancel₀ _ hw.ne'
  let x := 7*C 0/5
  have hx : x ∈ Icc (0:ℝ) 1.8 := ⟨by unfold x; positivity, by unfold x; linarith only [hb]⟩
  have hbx : x/b = 7*W 0/5 := by rw [div_eq_iff hb₀.ne']; unfold x; rw [← hbw]; ring
  have ht : 0.159887609 * C 0 ≤ b * W (x/b) - x := by
    rw [hbx]
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw).mp hk) hb₀.le
    unfold x
    rw [← hbw]
    linarith only [h]
  have hu : C x - x ≤ 0.157275766 * C 0 := (div_le_iff₀ h0).mp hc
  have hm := hl b a x hb₀ hp
  rw [← abs_of_pos hw, ← abs_mul, sub_mul, hbw] at hm
  have hn := hm.trans (abs_sub_le (C 0) (V 0) (a * W 0))
  rw [abs_sub_comm (C 0)] at hn
  change 0.000151 < |V 0 - a * W 0| + |V x - a * W (x / a)|
  linarith only [ha, ht, hu, he 0 (by norm_num), (abs_le.mp (he x hx)).2,
    (abs_le.mp hn).2, (neg_le_abs (V x - a * W (x/a)))]

theorem reject_width (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (hc : normalized C ≤ 0.157275766) (hw : 0 < W 0)
    (hk : 0.159887609 ≤ normalized W)
    (hl : ∀ (a b x : ℝ), 0 < a → 0 < b → |a * W (x / a) - b * W (x / b)| ≤ |a-b| * W 0)
    (he : ∀ x ∈ Icc (0:ℝ) 1.8, |V x - C x| ≤ 0.00155) :
    ∀ a : ℝ, 0 < a → ¬ ∀ x, V x = a * W (x / a) := by
  intro a hp h
  have H := width_gap ha hb hc hw hk hl he a hp
  simp [h] at H
  norm_num at H

end Kpz.Profile.UniformColour.Certificate
