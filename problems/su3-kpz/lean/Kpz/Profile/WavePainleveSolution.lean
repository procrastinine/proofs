module

public import Kpz.Profile.WavePainleveMaximum
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith

/-!
# A priori bounds for the positive decreasing solution of Painlevé II

There are no numerical initial values in the hypotheses. Concavity on
a short interval forces a lower bound on the left. An upper bound follows
by testing the equation at a maximum of the solution times a quadratic
cutoff.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

structure HastingsMcLeod (q v : ℝ → ℝ) : Prop where
  positive : ∀ s, 0 < q s
  decreasing : Antitone q
  first : ∀ s, HasDerivAt q (v s) s
  second : ∀ s, HasDerivAt v (s*q s + 2*(q s)^3) s

namespace HastingsMcLeod

variable {q v : ℝ → ℝ} (h : HastingsMcLeod q v)

include h

lemma nonpos (s : ℝ) : v s ≤ 0 := by
  rw [← (h.first s).deriv]
  exact h.decreasing.deriv_nonpos

lemma left {s : ℝ} (hs : s ≤ -8) : 1 ≤ q s := by
  by_contra! hx
  have hb : ∀ x ∈ Icc s (s+2), x*q x + 2*(q x)^3 ≤ -2 * q x := by
    intro x hx'
    have hq := h.positive x
    have hq' := (h.decreasing hx'.1).trans hx.le
    have ht : x + 2*(q x)^2 ≤ -2 := by
      nlinarith only [hs,hx'.2,hq,hq']
    linarith only [mul_le_mul_of_nonneg_right ht hq.le]
  have hmono : AntitoneOn v (Icc s (s+2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (h.second x).continuousAt.continuousWithinAt)
      (fun x _ => (h.second x).hasDerivWithinAt) (fun x h' =>
        (hb x (interior_subset h')).trans (by linarith only [h.positive x]))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope v (fun x => x*q x + 2*(q x)^3)
    (by linarith : s < s+1) (fun x _ => (h.second x).continuousAt.continuousWithinAt)
    (fun x _ => h.second x)
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope q v
    (by linarith : s+1 < s+2) (fun x _ => (h.first x).continuousAt.continuousWithinAt)
    (fun x _ => h.first x)
  rw [show s+1-s = 1 by ring, div_one] at he
  rw [show s+2-(s+1) = 1 by ring, div_one] at hu'
  have hdec := hmono (show s+1 ∈ Icc s (s+2) from ⟨by linarith,by linarith⟩)
    (show u ∈ Icc s (s+2) from ⟨by linarith only [hu.1],hu.2.le⟩) hu.1.le
  linarith only [hb t ⟨ht.1.le,by linarith only [ht.2]⟩,h.nonpos s,he,hu',hdec,
    h.decreasing ht.2.le,h.positive (s+1),h.positive (s+2)]

private lemma cutoff_deriv (a x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-(t-a)^2) * q t)
      ((-2*(x-a))*q x + (1-(x-a)^2)*v x) x := by
  convert ((((hasDerivAt_id' x).sub_const a).pow 2).const_sub 1).mul
    (h.first x) using 1
  simp

private lemma cutoff_second (a x : ℝ) :
    HasDerivAt (fun t : ℝ => (-2*(t-a))*q t + (1-(t-a)^2)*v t)
      ((1-(x-a)^2)*(x*q x + 2*(q x)^3) - 4*(x-a)*v x - 2*q x) x := by
  have ht := (hasDerivAt_id' x).sub_const a
  convert ((ht.const_mul (-2)).mul (h.first x)).add
    (((ht.pow 2).const_sub 1).mul (h.second x)) using 1
  simp
  ring

/-- A bound independent of the initial data, growing only linearly
for the square of the solution. -/
theorem growth (a : ℝ) : 2*q a^2 ≤ |a|+11 := by
  let g := fun t : ℝ => (1-(t-a)^2)*q t
  have hc : ContinuousOn g (Icc (a-1) (a+1)) :=
    fun x _ => (h.cutoff_deriv a x).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith)) hc
  have hbig : q a ≤ g x := by
    have ht : g a = q a := by simp [g]
    exact ht.ge.trans (hm (show a ∈ Icc (a-1) (a+1) by constructor <;> linarith))

  have hg := (h.positive a).trans_le hbig
  have ht : x ∈ Ioo (a-1) (a+1) := by
    rcases hx.1.eq_or_lt with h₀|h₀
    · rw [← h₀] at hg
      norm_num [g] at hg
    rcases hx.2.eq_or_lt with h₁|h₁
    · rw [h₁] at hg
      norm_num [g] at hg
    exact ⟨h₀,h₁⟩
  obtain ⟨he,he'⟩ := maximum_inside ht hm
    (fun t _ => (h.cutoff_deriv a t).hasDerivWithinAt)
    (h.cutoff_second a x).hasDerivWithinAt
  let r := 1 - (x-a)^2
  have hr : 0 ≤ r := by dsimp [r]; nlinarith only [hx.1,hx.2]
  have hr' : r ≤ 1 := sub_le_self _ (sq_nonneg _)
  by_contra! hbad
  have hf : 0 < x*r^2 + 2*(g x)^2 - 8*(x-a)^2 - 2*r := by
    have hf' : 0 ≤ (x+(|a|+1))*r^2 := mul_nonneg
      (by linarith only [hx.1,neg_le_abs a]) (sq_nonneg _)
    have hsq : (|a|+1)*r^2 ≤ |a|+1 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr hr')
    have hu : (x-a)^2 ≤ 1 := sub_nonneg.mp hr
    linarith only [hf',hsq,hu,hbad,hr',pow_le_pow_left₀ (h.positive a).le hbig 2]
  have hh := mul_pos hf (h.positive x)
  dsimp [r,g] at hh
  dsimp [r] at hr
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg he' hr,congrArg (fun z => 4*(x-a)*z) he]

lemma boundary : q (-144) ≤ 100 := by
  have hh := h.growth (-144)
  norm_num at hh
  nlinarith only [hh]

end HastingsMcLeod

end Kpz.Profile.Painleve
