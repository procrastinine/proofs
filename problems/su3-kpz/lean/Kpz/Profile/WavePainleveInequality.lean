module

public import Kpz.Profile.WavePainleveBarrier
public import Kpz.Profile.WavePainleveRanges

/-!
# Comparison at a point of contact

Factoring the difference of the cubic terms gives a coefficient large
enough to control the curvature of the barrier. For the lower comparison
the trial function is the approximation minus the barrier. This avoids
needing a sharp lower bound for the exact solution near the origin.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve

variable {s y z a : ℝ}

def factor (s y z : ℝ) := s + 2*(y^2+y*z+z^2)

private lemma far_factor (hs : -1 ≤ s + 2*y^2) (hy : 7/4 ≤ y)
    (hz : 1 ≤ z) : 4 ≤ factor s y z := by
  have hp := mul_le_mul hy hz (by norm_num) (by linarith : 0 ≤ y)
  unfold factor
  nlinarith only [hs,hp,hz]

private lemma near_factor (hs : 1/4 ≤ s + 6*y^2)
    (hy : 1/5 ≤ y) (hu : y ≤ 9) (hz : y - 1/10000 ≤ z) :
    1/5 ≤ factor s y z := by
  have hp := mul_le_mul_of_nonneg_left hz (by linarith only [hy] : 0 ≤ y)
  have hq := pow_le_pow_left₀ (by linarith only [hy] : 0 ≤ y - 1/10000) hz 2
  unfold factor
  linarith only [hp,hq,hu,hs]

private lemma right_factor (hs : 1/2 ≤ s) : 1/5 ≤ factor s y z := by
  unfold factor
  linarith only [hs,sq_nonneg (y+z),sq_nonneg y,sq_nonneg z]

lemma Safe.comparison (h : Safe s y) (hs : -144 ≤ s) (ht : s ≤ 48)
    (hl : s ≤ -8 → 1 ≤ z) (hz : y - barrier s ≤ z) :
    4*decay s + 1/10^74 < factor s y z * barrier s := by
  apply decay_compare hs
  rcases h.separate with ⟨hx,hy,he⟩|⟨hx,hy,he⟩|hx
  · exact .inl (far_factor he hy (hl hx))
  · have hx' : -52 ≤ s := by linarith only [hx]
    exact .inr ⟨hx',near_factor he hy h.upper (by linarith only [hz,barrier_small hx' ht])⟩
  exact .inr ⟨by linarith only [hx],right_factor hx⟩

lemma Safe.above (h : Safe s y) (hs : -144 ≤ s) (ht : s ≤ 48)
    (hl : s ≤ -8 → 1 ≤ z) (hz : 0 < z - y - barrier s)
    (he : |a - s*y - 2*y^3| ≤ 1/10^74) :
    0 < s*z + 2*z^3 - a - 4*decay s := by
  have hp := barrier_pos hs
  have hc := h.comparison hs ht hl (by linarith only [hz,hp] : y - barrier s ≤ z)
  have hk : 0 < factor s y z := by
    by_contra! hk
    linarith only [hc,mul_nonpos_of_nonpos_of_nonneg hk hp.le,decay_pos s]
  have hd := mul_lt_mul_of_pos_left (show barrier s < z-y by linarith only [hz]) hk
  unfold factor at hd hc
  linarith only [hd,hc,(abs_le.mp he).2]

lemma Safe.below (h : Safe s y) (hs : -144 ≤ s) (ht : s ≤ 48)
    (hl : s ≤ -8 → 1 ≤ y - barrier s)
    (he : |a - s*y - 2*y^3| ≤ 1/10^74) :
    s*(y-barrier s) + 2*(y-barrier s)^3 < a - 4*decay s := by
  have hc := h.comparison hs ht hl le_rfl
  unfold factor at hc
  linarith only [hc,(abs_le.mp he).1]

end Kpz.Profile.Painleve
