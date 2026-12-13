module

public import Kpz.Profile.WavePainlevePair

/-!
# Truncation of the Lax product

A bound on the increasing product suffices at the left end of the
integration interval. At the right end the exponential decay of q
offsets the possible growth of the first coordinate.
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

private lemma exp_integer {u : ℝ} {n : ℕ} (hu : (2.72:ℝ)^n ≤ u) : exp (n:ℝ) ≤ u := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact le_trans (pow_le_pow_left₀ (exp_pos _).le
    (show exp 1 ≤ 2.72 by linarith only [exp_one_lt_d9]) _) hu

namespace Lax

variable {U V q v : ℝ → ℝ} {y s : ℝ} {f : ℝ → State} (h : Lax q y U V)
    (hq : HastingsMcLeod q v) (ha : Approximation f)

include h

lemma bounded (hy : y ∈ Icc (0:ℝ) 2.31) (hs : s ≤ 36) : U s ≤ 10^19 := by
  have hp : phase y s ≤ (↑(42:ℕ):ℝ) := by
    unfold phase
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hs hy.1,hy.2,pow_nonneg hy.1 3]
  exact (h.growth s).trans ((exp_le_exp.mpr hp).trans (exp_integer (by norm_num)))

lemma weighted (hy : y ∈ Icc (0:ℝ) 2.31) (hs : 36 ≤ s) :
    U s^2 * tailExp 6 s ≤ 10^37 * tailExp 3 s := by
  have hp : 2*phase y s - 6*(s-36) ≤ (↑(84:ℕ):ℝ) - 3*(s-36) := by
    unfold phase
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ s by linarith),hs,pow_nonneg hy.1 3]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.left s) (h.growth s) 2)
    (tail_pos 6 s).le)
  rw [sq,← exp_add,← two_mul,tailExp,← exp_add,← sub_eq_add_neg]
  refine (exp_le_exp.mpr hp).trans ?_
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul_of_nonneg_right (exp_integer (by norm_num)) (tail_pos 3 s).le

include hq ha

lemma left_product : U (-52) * V (-52) ≤ 1/10^100 := by
  have hl := h.rate hq (by norm_num : (-52:ℝ) ≤ -20) (k:=3) (fun _ hx => ha.far hq hx.2)
  have hm := h.rate hq (by norm_num : (-20:ℝ) ≤ -9) (k:=2) (fun _ hx => ha.near hq hx.2)
  refine hl.trans ((mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans ?_)
  rw [mul_assoc,← exp_add]
  apply le_trans (mul_le_mul_of_nonneg_right (h.unit hq (-9)) (exp_pos _).le)
  rw [one_mul]
  exact exp_upper (n:=236) (by norm_num) (by norm_num)

lemma left_second (hy : 0 ≤ y) : V (-52) ≤ 1/10^50 := by
  have he := (mul_le_mul_of_nonneg_right (h.ordered hq hy (-52))
    (h.right (-52))).trans (h.left_product hq ha)
  by_contra! hb
  linarith only [he,mul_lt_mul_of_pos_left hb (show 0 < V (-52) by linarith only [hb]),hb]

lemma product_derivative (hy : y ∈ Icc (0:ℝ) 2.31) (hs : 36 ≤ s) :
    q s*(U s^2+V s^2) ≤ 1/10^22 * tailExp 3 s := by
  have h₁ := h.weighted hy hs
  have hv := pow_le_pow_left₀ (h.right s) (h.small hq hy.1 s) 2
  have ht : tailExp 6 s ≤ tailExp 3 s := exp_le_exp.mpr (by linarith only [hs])
  have h₂ := (mul_le_mul_of_nonneg_right hv (tail_pos 6 s).le)
  apply le_trans (mul_le_mul_of_nonneg_right (ha.right hq hs) (by positivity))
  linarith only [h₁,h₂,ht,tail_pos 3 s]

lemma right_product (hy : y ∈ Icc (0:ℝ) 2.31) (hs : 36 ≤ s) :
    1 ≤ U s*V s + 1/10^22 * tailExp 3 s := by
  apply tail_control h.normal (by norm_num : (0:ℝ) < 3)
  intro z hz
  exact ⟨_,h.product z,by linarith only [h.product_derivative hq ha hy (hs.trans hz),tail_pos 3 z]⟩

end Lax

end Kpz.Profile.Painleve
