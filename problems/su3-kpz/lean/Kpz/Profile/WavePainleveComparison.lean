module

public import Kpz.Profile.WavePainleveInequality
public import Kpz.Profile.WavePainleveSpline

/-!
# A uniform enclosure from a checked spline

The upper estimate uses the maximum of a difference. For the lower
estimate one maximizes a quotient and then compares the lower barrier
with a constant multiple of the positive solution at the contact point.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

variable {q v : ℝ → ℝ} {f : ℝ → State}

structure Approximation (f : ℝ → State) : Prop extends Correct f (-144) 48 where
  terminal : (f 48).q = 0
  stationary : (f 48).v = 0

namespace Approximation

variable (h : Approximation f) (hQ : HastingsMcLeod q v)
include h hQ

lemma upper {t : ℝ} (ht : t ∈ Icc (-144) 48) : q t - (f t).q ≤ barrier t := by
  let F := fun s => q s - (f s).q - barrier s
  let G := fun s => v s - (f s).v - speed s
  have hf : ∀ s ∈ Icc (-144) 48, HasDerivWithinAt F (G s) (Icc (-144) 48) s :=
    fun s hs => ((hQ.first s).hasDerivWithinAt.sub (h.first s hs)).sub
      (barrier_first s).hasDerivWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (show ContinuousOn F (Icc (-144) 48) from fun s hs => (hf s hs).continuousWithinAt)
  by_contra! hx
  have hp : 0 < F s := lt_of_lt_of_le (sub_pos.mpr hx) (hm ht)
  dsimp [F] at hp
  rcases hs.1.eq_or_lt with he|ha
  · subst s
    have hy : 7/4 ≤ (f (-144)).q := by
      linarith only [(h.safe _ hs).far (by norm_num)]
    linarith only [hy,hp,barrier_left,hQ.boundary]
  rcases hs.2.eq_or_lt with he|hb
  · subst s
    have hd := maximum_at_right (by norm_num) hm (hf _ hs)
    dsimp [G] at hd
    linarith only [hd,h.stationary,hQ.nonpos 48,speed_right]
  have hdd := ((hQ.second s).hasDerivWithinAt.sub (h.second s hs)).sub
    (speed_first s).hasDerivWithinAt
  exact (not_lt_of_ge (maximum_inside ⟨ha,hb⟩ hm hf hdd).2)
    ((h.safe s hs).above hs.1 hs.2 hQ.left hp (h.residual s hs))

lemma lower {t : ℝ} (ht : t ∈ Icc (-144) 48) : (f t).q - barrier t ≤ q t := by
  let L := fun s => (f s).q - barrier s
  have hc : ContinuousOn L (Icc (-144) 48) :=
    fun x hx => ((h.first x hx).sub (barrier_first x).hasDerivWithinAt).continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩
    (hc.div (show ContinuousOn q (Icc (-144) 48) from fun x _ =>
      (hQ.first x).continuousAt.continuousWithinAt) (fun x _ => (hQ.positive x).ne'))
  let k := L s / q s
  have hk : L s = k * q s := (div_mul_cancel₀ _ (hQ.positive s).ne').symm
  by_contra! hx
  have hk' : 1 < k := lt_of_lt_of_le ((one_lt_div (hQ.positive t)).mpr hx) (hm ht)
  have hs' : q s < L s := hk.symm ▸ (lt_mul_of_one_lt_left (hQ.positive s) hk')
  rcases hs.1.eq_or_lt with he|ha
  · subst s
    dsimp [L] at hs'
    linarith only [hs',hQ.positive (-144),(h.safe _ hs).upper,barrier_left]
  rcases hs.2.eq_or_lt with he|hb
  · subst s
    dsimp [L] at hs'
    linarith only [hs',hQ.positive 48,h.terminal,barrier_pos (by norm_num : (-144:ℝ) ≤ 48)]
  let F := fun x => L x - k*q x
  let G := fun x => (f x).v - speed x - k*v x
  have hmax : IsMaxOn F (Icc (-144) 48) s := by
    intro x hx'
    have hle : L x / q x ≤ k := hm hx'
    change L x - k*q x ≤ L s - k*q s
    rw [hk,sub_self]
    exact sub_nonpos.mpr ((div_le_iff₀ (hQ.positive x)).mp hle)
  have hf : ∀ x ∈ Icc (-144) 48, HasDerivWithinAt F (G x) (Icc (-144) 48) x :=
    fun x hx' => ((h.first x hx').sub (barrier_first x).hasDerivWithinAt).sub
      ((hQ.first x).const_mul k).hasDerivWithinAt
  have hdd := ((h.second s hs).sub (speed_first s).hasDerivWithinAt).sub
    ((hQ.second s).const_mul k).hasDerivWithinAt
  have h₀ := (maximum_inside ⟨ha,hb⟩ hmax hf hdd).2
  have h₁ : s*L s + 2*(L s)^3 < (f s).a - 4*decay s :=
    (h.safe s hs).below hs.1 hs.2 (fun hh => (hQ.left hh).trans hs'.le) (h.residual s hs)
  rw [hk] at h₁
  have h₂ := mul_lt_mul_of_pos_right
    (show k < k^3 by nlinarith only [hk',mul_pos (sub_pos.mpr hk') (sq_pos_of_pos
      (show 0 < k by linarith only [hk']))]) (pow_pos (hQ.positive s) 3)
  linarith only [h₀,h₁,h₂]

theorem enclosure {t : ℝ} (ht : t ∈ Icc (-52) 48) :
    |q t - (f t).q| ≤ 1/10^70 := by
  have hs : t ∈ Icc (-144:ℝ) 48 := ⟨by linarith only [ht.1],ht.2⟩
  exact (abs_le.mpr ⟨by linarith only [h.lower hQ hs],h.upper hQ hs⟩).trans
    (barrier_small ht.1 ht.2)

end Approximation

end Kpz.Profile.Painleve
