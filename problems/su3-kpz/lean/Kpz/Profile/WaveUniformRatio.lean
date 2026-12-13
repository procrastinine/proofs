module

public import Kpz.Profile.WaveUniformLarge

/-!
# Moving the spatial point with the measured width

The limiting variance is Lipschitz. Consequently an error at the
origin bounds the additional cost of evaluating the curve in the
units of the finite-colour measurement.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

namespace Certificate

variable {A d u v : ℝ}

/-- The normalized covariance with both height and separation
measured in units of the value at the origin. -/
def normalized (V : ℝ → ℝ) : ℝ := (V (7*V 0/5) - 7*V 0/5) / V 0

theorem ratio_bounds {V W : ℝ → ℝ} (ha : 1 ≤ A) (hb : A ≤ 1.245)
    (h₀ : V 0 = A) (h₁ : 0.1572757655 ≤ normalized V)
    (h₂ : normalized V ≤ 0.1572757657)
    (hl : ∀ x y, |V x - V y| ≤ |x-y|)
    (he : ∀ x ∈ Icc (0:ℝ) 5, |W x - V x| ≤ 1/10^11) :
    0.157275765 < normalized W ∧ normalized W < 0.157275766 := by
  have hA := zero_lt_one.trans_le ha
  have hh := he 0 (by simp)
  rw [h₀] at hh
  obtain ⟨hp,hq⟩ := abs_le.mp hh
  have hw : 0 < W 0 := by linarith only [ha,hp]
  have hx : 7*W 0/5 ∈ Icc (0:ℝ) 5 :=
    ⟨by positivity, by linarith only [hb,hq]⟩
  have ht := hl (7*W 0/5) (7*A/5)
  rw [show 7*W 0/5 - 7*A/5 = 7/5*(W 0-A) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<7/5)] at ht
  have hu : |W (7*W 0/5) - V (7*A/5)| ≤ 3/10^11 := by
    linarith only [abs_sub_le (W (7*W 0/5)) (V (7*W 0/5)) (V (7*A/5)), he _ hx, ht, hh]
  unfold normalized at *
  rw [h₀] at h₁ h₂
  constructor
  · rw [lt_div_iff₀ hw]
    linarith only [ha,hq,(le_div_iff₀ hA).mp h₁,(abs_le.mp hu).1]
  · rw [div_lt_iff₀ hw]
    linarith only [ha,hp,(div_le_iff₀ hA).mp h₂,(abs_le.mp hu).2]

end Certificate

end Kpz.Profile.UniformColour
