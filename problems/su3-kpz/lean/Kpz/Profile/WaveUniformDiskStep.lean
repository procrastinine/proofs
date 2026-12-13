import Kpz.Profile.WaveUniformCellGap
import Kpz.Profile.WaveUniformSizeStep

/-!
# A row near the origin on a finite disk

Small widths and rapidities give simultaneous bounds for the
unitary part of the update, the real logarithm and the error in
replacing the latter by its value at rapidity zero.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {R : ℝ} {s : ι → RowLabel}
  {L : List ι} {i : ι}

open scoped ComplexConjugate

variable {w : ℂ} {a : RowLabel} {H : ℝ}

private lemma exp_ratio_small {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    ‖Complex.exp (Complex.log (1+u) - Complex.log (1 + -u)) - 1‖ ≤ 4*‖u‖ := by
  have h₁ : 1+u ≠ 0 := by
    apply norm_pos_iff.mp
    have h := norm_sub_le (1+u) u
    rw [add_sub_cancel_right,norm_one] at h
    linarith only [hu,h]
  have h₂ : 1/2 ≤ ‖1 + -u‖ := by
    have h := norm_sub_le (1 + -u) (-u)
    rw [add_sub_cancel_right,norm_one,norm_neg] at h
    linarith only [hu,h]
  have h₃ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) h₂
  have h₄ := norm_pos_iff.mp h₃
  rw [Complex.exp_sub,Complex.exp_log h₁,Complex.exp_log h₄,
    div_sub_one h₄,show 1+u-(1 + -u)=2*u by ring,norm_div,norm_mul,Complex.norm_ofNat,
    div_le_iff₀ h₃]
  linarith only [mul_le_mul_of_nonneg_left h₂ (norm_nonneg u)]

lemma moveSize_bound (hr : 0 < R) (ha : Small R a) (hw : ‖w‖ ≤ 1) :
    moveSize ((Argument.rational R a ha).value w) ≤ 32*a.r^2*R^2 := by
  let u := halfShift R a w
  have hm : ‖u‖ ≤ 1/2 := (ha.bound hw).trans ha.2
  have hu : ‖u‖ ≤ a.r*R := by simpa [abs_of_pos hr] using ha.bound hw
  have hb := exp_ratio_small hm
  have hc := exp_ratio_small (u:=-u) (by rwa [norm_neg])
  rw [norm_neg,neg_neg] at hc
  let z := (Argument.rational R a ha).value w
  have hz : z = Complex.log (1+u) - Complex.log (1 + -u) := rfl
  change moveSize z ≤ _
  have he : Complex.exp (conj (-z))-1 = conj (Complex.exp (-z)-1) := by
    rw [Complex.exp_conj,map_sub,map_one]
  rw [moveSize,he,Complex.norm_conj,hz,neg_sub]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (pow_le_pow_left₀ (norm_nonneg _) hc 2)).trans ?_
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2]

lemma response_zero (hr : 0 < R) (hw : ‖w‖ = 1) : |(response R 0 w).re| ≤ R := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  simp [response,hw,Real.norm_of_nonneg hr.le]

lemma argument_near_zero (hr : 0 < R) (ha : Small R a) (hw : ‖w‖ = 1)
    (h₁ : a.r ≤ H) (h₂ : |a.v| ≤ H) :
    |((Argument.rational R a ha).value w).re - (response R 0 w).re*a.r| ≤ 6*a.r*R^2*H := by
  rw [mul_comm _ a.r]
  exact argument_linear hr ha hw (by simp) h₁ (by simpa)

lemma argument_near_bound (hr : 0 < R) (ha : Small R a) (hw : ‖w‖ = 1)
    (h₁ : a.r ≤ H) (h₂ : |a.v| ≤ H) (h₃ : 6*R*H ≤ 1) :
    |((Argument.rational R a ha).value w).re| ≤ 2*a.r*R := by
  have ht := mul_le_mul_of_nonneg_right (response_zero hr hw) a.positive.le
  rw [← abs_of_pos a.positive,← abs_mul] at ht
  rw [abs_of_pos a.positive] at ht
  have hu := abs_sub_abs_le_abs_sub ((Argument.rational R a ha).value w).re
    ((response R 0 w).re*a.r)
  linarith only [hu,ht,argument_near_zero hr ha hw h₁ h₂,
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg a.positive.le hr.le)]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
