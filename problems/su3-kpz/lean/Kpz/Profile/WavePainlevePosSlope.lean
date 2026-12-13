module

public import Kpz.Profile.WavePainleveDecay
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-!
# The logarithmic slope of the positive Painlevé solution

Write a for minus the logarithmic derivative and w for its derivative.
We first compare q with an exponential on the right. The equation for
w then excludes any negative interior minimum.
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve.HastingsMcLeod

def logSlope (q v : ℝ → ℝ) (x : ℝ) := -(v x / q x)

def bending (q v : ℝ → ℝ) (x : ℝ) := logSlope q v x ^ 2 - x - 2 * q x ^ 2

private def change (q v : ℝ → ℝ) (x : ℝ) :=
  2 * logSlope q v x * bending q v x - 1 + 4 * logSlope q v x * q x ^ 2

variable {q v : ℝ → ℝ} (h : HastingsMcLeod q v)

include h

lemma logSlope_nonneg (x : ℝ) : 0 ≤ logSlope q v x :=
  neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (h.nonpos x) (h.positive x).le)

lemma logSlope_mul (x : ℝ) : logSlope q v x * q x = -v x := by
  rw [logSlope, neg_mul, div_mul_cancel₀ _ (h.positive x).ne']

lemma logSlope_deriv (x : ℝ) : HasDerivAt (logSlope q v) (bending q v x) x := by
  have hx := (h.positive x).ne'
  refine ((h.second x).div (h.first x) hx).neg.congr_deriv ?_
  unfold bending logSlope
  field_simp
  ring

private lemma change_deriv₁ (x : ℝ) : HasDerivAt (bending q v) (change q v x) x := by
  refine ((((h.logSlope_deriv x).pow 2).sub (hasDerivAt_id' x)).sub
    (((h.first x).pow 2).const_mul 2)).congr_deriv ?_
  unfold change
  rw [show v x = -(logSlope q v x * q x) by simp [h.logSlope_mul x]]
  ring

private lemma change_deriv₂ (x : ℝ) :
    HasDerivAt (change q v)
      (2 * logSlope q v x * change q v x + 2 * bending q v x *
        (bending q v x + 2 * q x ^ 2) - 8 * logSlope q v x ^ 2 * q x ^ 2) x := by
  refine (((((h.logSlope_deriv x).const_mul 2).mul (h.change_deriv₁ x)).sub_const 1).add
    (((h.logSlope_deriv x).const_mul 4).mul ((h.first x).pow 2))).congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [show v x = -(logSlope q v x * q x) by simp [h.logSlope_mul x]]
  ring

lemma vanishes_right : Tendsto q atTop (𝓝 0) := by
  have ht := (tail_limit (by norm_num : (0:ℝ) < 6)).const_mul (q 36)
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun x => (h.positive x).le)
    ((eventually_ge_atTop 36).mono fun _ hx => h.exponential hx) ht

lemma logSlope_sq (x : ℝ) : x ≤ logSlope q v x ^ 2 := by
  let g := fun z => v z ^ 2 - x * q z ^ 2
  have hg : 0 ≤ g x := by
    have ht := (h.vanishes_right.pow 2).const_mul (-x)
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero] at ht
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop x] with y hy
    have he : g y ≤ g x := by
      apply falling hy
      intro z hz
      refine ⟨_,((h.second z).pow 2).sub (((h.first z).pow 2).const_mul x),?_⟩
      have hp : 0 ≤ (z - x) * q z + 2 * q z ^ 3 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hz.1) (h.positive z).le)
          (by have := h.positive z; positivity)
      norm_num
      linarith only [mul_nonpos_of_nonpos_of_nonneg (h.nonpos z) hp]
    exact le_trans (by dsimp [g]; linarith only [sq_nonneg (v y)]) he
  rw [logSlope, neg_sq, div_pow]
  exact (le_div_iff₀ (sq_pos_of_pos (h.positive x))).mpr (sub_nonneg.mp hg)

private lemma drop {x y c : ℝ} (hxy : x ≤ y)
    (hc : ∀ z ∈ Icc x y, bending q v z ≤ c) :
    -c * (y-x) ≤ logSlope q v x - logSlope q v y := by
  have he := estimate (f:=fun z => -logSlope q v z) (c:=-c) hxy
    (fun z hz => ⟨_,(h.logSlope_deriv z).neg.hasDerivWithinAt,neg_le_neg (hc z hz)⟩)
  simpa only [neg_sub_neg] using he

private lemma rises_right {x : ℝ} (hx : bending q v x < 0) :
    ∃ r, x < r ∧ bending q v x < bending q v r := by
  by_contra! ht
  have hc := neg_pos.mpr hx
  let r := x + (logSlope q v x + 1) / -bending q v x
  have hr : x < r := lt_add_of_pos_right _ (div_pos
    (add_pos_of_nonneg_of_pos (h.logSlope_nonneg x) one_pos) hc)
  have he := h.drop (c:=bending q v x) hr.le (fun z hz =>
    hz.1.eq_or_lt.elim (fun hh => by rw [hh]) (ht z))
  rw [show r-x = (logSlope q v x + 1) / -bending q v x by dsimp [r]; ring,
    mul_div_cancel₀ _ hc.ne'] at he
  linarith only [he,h.logSlope_nonneg r]

private lemma rises_left {x : ℝ} (hx : bending q v x < 0) :
    ∃ l, l < x ∧ bending q v x < bending q v l := by
  by_contra! ht
  have hc := neg_pos.mpr hx
  let l := min 0 (x - 4 / -bending q v x)
  have hl : l < x := (min_le_right 0 _).trans_lt (sub_lt_self x (by positivity))
  have he := h.drop (c:=bending q v x) hl.le (fun z hz =>
    hz.2.eq_or_lt.elim (fun hh => by rw [hh]) (ht z))
  have hb : 4 ≤ logSlope q v l := by
    have hh := (div_le_iff₀' hc).mp (show 4 / -bending q v x ≤ x-l by
      linarith only [show l ≤ x - 4 / -bending q v x from min_le_right 0 _])
    linarith only [he,hh,h.logSlope_nonneg x]
  have hm := h.growth l
  rw [abs_of_nonpos (show l ≤ 0 from min_le_left 0 _)] at hm
  have hp := (ht l hl).trans_lt hx
  unfold bending at hp
  linarith only [hp,hm,pow_le_pow_left₀ (by norm_num) hb 2]

/-- The logarithmic slope of the decreasing solution is nondecreasing. -/
theorem bending_nonneg (x : ℝ) : 0 ≤ bending q v x := by
  by_contra! hx
  obtain ⟨l,hl,hl'⟩ := h.rises_left hx
  obtain ⟨r,hr,hr'⟩ := h.rises_right hx
  have hc : Continuous (fun t => -bending q v t) :=
    continuous_iff_continuousAt.mpr fun t => (h.change_deriv₁ t).neg.continuousAt
  have hx' : x ∈ Icc l r := ⟨hl.le,hr.le⟩
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx'⟩ hc.continuousOn
  have hle : bending q v s ≤ bending q v x := neg_le_neg_iff.mp (hm hx')
  have hi : s ∈ Ioo l r := by
    refine ⟨hs.1.lt_of_ne ?_,hs.2.lt_of_ne ?_⟩
    · rintro rfl
      exact not_lt.mpr hle hl'
    · rintro rfl
      exact not_lt.mpr hle hr'
  obtain ⟨hd,he⟩ := maximum_inside (g:=fun z => -change q v z) hi hm
    (fun z _ => (h.change_deriv₁ z).neg.hasDerivWithinAt)
    (h.change_deriv₂ s).neg.hasDerivWithinAt
  have hd' : change q v s = 0 := neg_eq_zero.mp hd
  have hn : logSlope q v s ≠ 0 := by
    intro h₀
    unfold change at hd'
    rw [h₀] at hd'
    norm_num at hd'
  have hv : 0 ≤ bending q v s + 2 * q s ^ 2 := by
    unfold bending
    linarith only [h.logSlope_sq s]
  rw [hd'] at he
  have hh : 0 < logSlope q v s ^ 2 * q s ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_pos (h.positive _))
  linarith only [he,hh,mul_nonpos_of_nonpos_of_nonneg (hle.trans hx.le) hv]

theorem logSlope_monotone : Monotone (logSlope q v) :=
  fun _ _ he => growing he (fun x _ => ⟨_, h.logSlope_deriv x, h.bending_nonneg x⟩)

theorem logSlope_pos (x : ℝ) : 0 < logSlope q v x := by
  refine (h.logSlope_nonneg x).lt_of_ne ?_
  intro hh
  have hs : IsLocalMin (logSlope q v) x := Eventually.of_forall (fun y =>
    (le_of_eq hh.symm).trans (h.logSlope_nonneg y))
  have hd := hs.hasDerivAt_eq_zero (h.logSlope_deriv x)
  have ht : IsLocalMin (bending q v) x := Eventually.of_forall (fun y =>
    hd.le.trans (h.bending_nonneg y))
  have he := ht.hasDerivAt_eq_zero (h.change_deriv₁ x)
  unfold change at he
  rw [← hh] at he
  norm_num at he

theorem logSlope_bound (x : ℝ) : x + 2 * q x ^ 2 ≤ logSlope q v x ^ 2 := by
  have hw := h.bending_nonneg x
  unfold bending at hw
  linarith only [hw]

end Kpz.Profile.Painleve.HastingsMcLeod
