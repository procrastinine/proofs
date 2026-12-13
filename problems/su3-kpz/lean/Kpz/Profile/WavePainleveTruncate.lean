module

public import Kpz.Profile.WavePainleveHeights

/-!
# Reduction to a bounded integration interval

Both improper integrals can be evaluated between −52 and 36. The
error bounds here apply uniformly through the last spatial argument
needed in the comparison with a freely chosen width.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve

lemma tail_linear {s : ℝ} (hs : 36 ≤ s) :
    s * tailExp 6 s ≤ 36 * tailExp 3 s := by
  have hr : s ≤ 36*exp (3*(s-36)) := by
    linarith only [hs,add_one_le_exp (3*(s-36))]
  apply le_trans (mul_le_mul_of_nonneg_right hr (tail_pos 6 s).le)
  rw [mul_assoc,tailExp,← exp_add,show 3*(s-36)+-(6*(s-36)) = -(3*(s-36)) by ring]
  exact le_rfl

namespace Height

variable {q v U V H F G I : ℝ → ℝ} {s b a y : ℝ} {f : ℝ → State}
  (h : Height F G y I a) (hp : Lax q y U V) (hg : Cumulative U V y G)
  (hw : Weight q b H F) (hq : HastingsMcLeod q v) (ha : Approximation f)
  (hy : y ∈ Icc (0:ℝ) 2.31)

include h hp hg hw

lemma nonneg (s : ℝ) : 0 ≤ I s := by
  apply left_limit h.left
  exact fun z _ => ⟨_,h.first z,mul_nonneg (hw.nonneg z) (hg.nonneg hp z)⟩

include hq ha

lemma initial : I (-52) ≤ 1/10^100 := by
  have hl := hg.left.sub h.left
  rw [sub_zero] at hl
  have hb := (hg.before hp hq (show (-52:ℝ) ≤ -8 by norm_num)).trans (hp.left_product hq ha)
  apply le_trans _ hb
  apply sub_nonneg.mp
  apply left_limit (x:= -52) hl
  intro z hz
  have he := mul_le_of_le_one_left (hg.nonneg hp z) (hw.unit z)
  exact ⟨_,(hg.first z).sub (h.first z),sub_nonneg.mpr
    (he.trans (hg.before hp hq (by linarith only [hz])))⟩

lemma after_lower (hs : 36 ≤ s) :
    a ≥ I s - (s-y^2)^2/2 - 1/10^22 * tailExp 3 s := by
  suffices -a ≤ -(I s - (s-y^2)^2/2) + 1/10^22 * tailExp 3 s by linarith only [this]
  apply tail_control (x:=s) h.right.neg (by norm_num : (0:ℝ) < 3)
  intro z hz
  have ht := hs.trans hz
  have he : z-y^2 - F z*G z ≤ z * (1-F z) := by
    have h₁ := mul_le_mul_of_nonneg_left (hg.baseline hp hq z) (hw.nonneg z)
    have h₂ := mul_nonneg (sub_nonneg.mpr (hw.unit z)) (sq_nonneg y)
    linarith only [h₁,h₂]
  have h₃ := mul_le_mul_of_nonneg_left (hw.tail_F hq ha ht)
    (show (0:ℝ) ≤ z by linarith only [ht])
  refine ⟨_,((h.first z).sub
    ((((hasDerivAt_id' z).sub_const (y^2)).pow 2).div_const 2)).neg,?_⟩
  norm_num
  linarith only [he,h₃,tail_linear ht,tail_pos 3 z]

include hy

lemma after_upper (hs : 36 ≤ s) :
    a ≤ I s - (s-y^2)^2/2 + 1/10^22 * tailExp 3 s := by
  apply tail_control (x:=s) h.right (by norm_num : (0:ℝ) < 3)
  intro z hz
  have he := (mul_le_of_le_one_left (hg.nonneg hp z) (hw.unit z)).trans
    (hg.after hp hq ha hy (hs.trans hz))
  refine ⟨_,(h.first z).sub ((((hasDerivAt_id' z).sub_const (y^2)).pow 2).div_const 2),?_⟩
  norm_num
  linarith only [he,tail_pos 3 z]

theorem truncate :
    |a - (I 36 - I (-52) - (36-y^2)^2/2)| ≤ 1/10^21 := by
  have hl := h.after_lower hp hg hw hq ha (le_refl 36)
  have hr := h.after_upper hp hg hw hq ha hy (le_refl 36)
  rw [tailExp,sub_self,mul_zero,neg_zero,exp_zero] at hl hr
  exact abs_le.mpr ⟨by linarith only [hl,h.nonneg hp hg hw (-52)],
    by linarith only [hr,h.initial hp hg hw hq ha]⟩

end Height

end Kpz.Profile.Painleve
