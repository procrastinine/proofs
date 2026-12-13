module

public import Kpz.Profile.WavePainleveEstimate

/-!
# Bounds on the scalar solution outside the integration interval

A positive decreasing solution of the equation satisfies q' ≤ −6q
on the ray s ≥ 36. Multiplication by an exponential proves this without
any assumption on the limiting value of its derivative.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve

variable {q v : ℝ → ℝ} {f : ℝ → State} {s : ℝ}

namespace HastingsMcLeod
variable (h : HastingsMcLeod q v)
include h

lemma upper_deriv (hs : 36 ≤ s) : v s + 6*q s ≤ 0 := by
  let g := fun z => (v z + 6*q z)*tailExp 6 z
  have hg {y : ℝ} (hy : s ≤ y) : g s ≤ g y := by
    apply growing hy
    intro z hz
    refine ⟨_,((h.second z).add ((h.first z).const_mul 6)).mul (tail_deriv 6 z),?_⟩
    have hp : 0 ≤ (z - 36)*q z + 2*(q z)^3 :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr (hs.trans hz.1)) (h.positive z).le)
        (by have := h.positive z; positivity)
    simp only [Pi.add_apply]
    linarith only [mul_nonneg hp (tail_pos 6 z).le]
  have hb : g s ≤ 0 := by
    have hl := (tail_limit (by norm_num : (0:ℝ) < 6)).const_mul (6*q s)
    rw [mul_zero] at hl
    apply ge_of_tendsto hl
    filter_upwards [eventually_ge_atTop s] with y hy
    exact (hg hy).trans (mul_le_mul_of_nonneg_right
      (by linarith only [h.nonpos y,h.decreasing hy] : v y + 6*q y ≤ 6*q s) (tail_pos 6 y).le)
  exact nonpos_of_mul_nonpos_left hb (tail_pos 6 s)

lemma exponential (hs : 36 ≤ s) : q s ≤ q 36 * tailExp 6 s := by
  let g := fun x => q x * exp (6*(x-36))
  have hg : g s ≤ g 36 := by
    apply falling hs
    intro z hz
    refine ⟨_,(h.first z).mul ((((hasDerivAt_id' z).sub_const (36:ℝ)).const_mul 6).exp),?_⟩
    linarith only [mul_nonpos_of_nonpos_of_nonneg (h.upper_deriv hz.1)
      (exp_pos (6*(z-36))).le]
  dsimp [g] at hg
  rw [sub_self,mul_zero,exp_zero,mul_one] at hg
  rw [tailExp,exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr hg

end HastingsMcLeod

namespace Approximation
variable (h : Approximation f) (hq : HastingsMcLeod q v)
include h hq

lemma bounded (hs : s ∈ Icc (-52) 48) : q s ≤ 10 := by
  have ht := (h.safe s ⟨by linarith only [hs.1],hs.2⟩).upper
  linarith only [ht,(abs_le.mp (h.enclosure hq hs)).2]

lemma far (hs : s ≤ -20) : 3 ≤ q s := by
  have ht := (h.safe (-20) (by norm_num)).far le_rfl
  linarith only [ht,(abs_le.mp (h.enclosure hq (by norm_num : (-20:ℝ) ∈ Icc (-52) 48))).1,
    hq.decreasing hs]

lemma near (hs : s ≤ -9) : 2 ≤ q s := by
  have ht := (h.safe (-9) (by norm_num)).near le_rfl
  linarith only [ht,(abs_le.mp (h.enclosure hq (by norm_num : (-9:ℝ) ∈ Icc (-52) 48))).1,
    hq.decreasing hs]

lemma right (hs : 36 ≤ s) : q s ≤ 2/10^60 * tailExp 6 s := by
  have ht := (h.safe 36 (by norm_num)).right le_rfl
  refine (hq.exponential hs).trans (mul_le_mul_of_nonneg_right ?_ (tail_pos 6 s).le)
  linarith only [ht,(abs_le.mp (h.enclosure hq (by norm_num : (36:ℝ) ∈ Icc (-52) 48))).2]

end Approximation

end Kpz.Profile.Painleve
