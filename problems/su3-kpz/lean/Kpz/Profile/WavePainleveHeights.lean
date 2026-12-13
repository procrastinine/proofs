module

public import Kpz.Profile.WavePainleveProduct

/-!
# Normalizations of the two reference integrals

For the colour limit the weight is one. For the stationary KPZ height
it is the Tracy–Widom distribution function. A primitive at each end
of the real line expresses the improper integral without cancellation
of separate divergent integrals.
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

structure Weight (q : ℝ → ℝ) (b : ℝ) (H F : ℝ → ℝ) : Prop where
  range : b ∈ Icc (0:ℝ) 1
  first : ∀ s, HasDerivAt H (-b*q s^2) s
  second : ∀ s, HasDerivAt F (H s*F s) s
  logLimit : Tendsto H atTop (𝓝 0)
  normal : Tendsto F atTop (𝓝 1)
  nonneg : ∀ s, 0 ≤ F s

structure Cumulative (U V : ℝ → ℝ) (y : ℝ) (G : ℝ → ℝ) : Prop where
  first : ∀ s, HasDerivAt G (U s*V s) s
  left : Tendsto G atBot (𝓝 0)
  right : Tendsto (fun s => G s - (s-y^2)) atTop (𝓝 0)

structure Height (F G : ℝ → ℝ) (y : ℝ) (I : ℝ → ℝ) (a : ℝ) : Prop where
  first : ∀ s, HasDerivAt I (F s*G s) s
  left : Tendsto I atBot (𝓝 0)
  right : Tendsto (fun s => I s - (s-y^2)^2/2) atTop (𝓝 a)

variable {q v U V H F G I : ℝ → ℝ} {s b a y : ℝ} {f : ℝ → State}

namespace Weight

lemma one (q : ℝ → ℝ) : Weight q 0 (fun _ => 0) (fun _ => 1) := by
  refine ⟨by norm_num,?_,?_,tendsto_const_nhds,tendsto_const_nhds,fun _ => zero_le_one⟩
  · intro s
    simpa using hasDerivAt_const s (0:ℝ)
  intro s
  simpa using hasDerivAt_const s (1:ℝ)

variable (h : Weight q b H F)
include h

lemma positive (s : ℝ) : 0 ≤ H s :=
  right_limit h.logLimit (fun x _ =>
    ⟨_,h.first x,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.range.1) (sq_nonneg _)⟩)

lemma unit (s : ℝ) : F s ≤ 1 := by
  apply ge_of_tendsto h.normal
  filter_upwards [eventually_ge_atTop s] with x hx
  exact growing hx (fun z _ => ⟨_,h.second z,mul_nonneg (h.positive z) (h.nonneg z)⟩)

variable (hq : HastingsMcLeod q v) (ha : Approximation f)
include hq ha

lemma tail_H (hs : 36 ≤ s) : H s ≤ 1/10^110 * tailExp 6 s := by
  have hh := h.logLimit.neg
  rw [neg_zero] at hh
  suffices 0 ≤ -H s + 1/10^110 * tailExp 6 s by linarith only [this]
  apply tail_control hh (by norm_num : (0:ℝ) < 6) (x:=s)
  intro z hz
  have ht := hs.trans hz
  have he := ha.right hq ht
  have hp := tail_pos 6 z
  have hz' : q z ≤ 2/10^60 :=
    he.trans (mul_le_of_le_one_right (by norm_num) (tail_le_one (by norm_num) ht))
  have hx := mul_le_mul he hz' (hq.positive z).le (by positivity)
  have hb := mul_le_mul_of_nonneg_right h.range.2 (sq_nonneg (q z))
  exact ⟨_,(h.first z).neg,by linarith only [hx,hb,hp]⟩

lemma tail_F (hs : 36 ≤ s) : 1 ≤ F s + 1/10^110 * tailExp 6 s := by
  apply tail_control h.normal (by norm_num : (0:ℝ) < 6)
  intro z hz
  have he := (mul_le_of_le_one_right (h.positive z) (h.unit z)).trans (h.tail_H hq ha (hs.trans hz))
  exact ⟨_,h.second z,by linarith only [he,tail_pos 6 z]⟩

end Weight

namespace Cumulative

variable (h : Cumulative U V y G) (hp : Lax q y U V)
include h hp

lemma nonneg (s : ℝ) : 0 ≤ G s :=
  left_limit h.left fun z _ => ⟨_,h.first z,mul_nonneg (hp.left z) (hp.right z)⟩

lemma increasing : Monotone G := by
  intro u w huw
  exact growing huw (fun z _ => ⟨_,h.first z,mul_nonneg (hp.left z) (hp.right z)⟩)

variable (hq : HastingsMcLeod q v)
include hq

lemma baseline (s : ℝ) : s-y^2 ≤ G s := by
  apply sub_nonneg.mp
  apply right_limit (x:=s) h.right
  intro z _
  exact ⟨_,(h.first z).sub ((hasDerivAt_id' z).sub_const (y^2)),sub_nonpos.mpr (hp.unit hq z)⟩

lemma before (hs : s ≤ -8) : G s ≤ U s*V s := by
  apply sub_nonneg.mp
  have ht := h.left.neg
  rw [neg_zero] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_le_atBot s] with t ht'
  have h₀ : -G t ≤ U t*V t-G t := by
    linarith only [mul_nonneg (hp.left t) (hp.right t)]
  apply h₀.trans
  apply growing (f:=fun x => U x*V x - G x) ht'
  intro x hx
  have he := mul_le_mul_of_nonneg_right (hq.left (hx.2.trans hs))
    (add_nonneg (sq_nonneg (U x)) (sq_nonneg (V x)))
  exact ⟨_,(hp.product x).sub (h.first x),by
    linarith only [he,sq_nonneg (U x-V x),mul_nonneg (hp.left x) (hp.right x)]⟩

variable (ha : Approximation f) (hy : y ∈ Icc (0:ℝ) 2.31)
include ha hy

lemma after (hs : 36 ≤ s) : G s ≤ s-y^2 + 1/10^22 * tailExp 3 s := by
  have ht := h.right.neg
  rw [neg_zero] at ht
  suffices 0 ≤ -(G s-(s-y^2)) + 1/10^22 * tailExp 3 s by linarith only [this]
  apply tail_control (x:=s) ht (by norm_num : (0:ℝ) < 3)
  intro z hz
  have he := hp.right_product hq ha hy (hs.trans hz)
  exact ⟨_,((h.first z).sub ((hasDerivAt_id' z).sub_const (y^2))).neg,
    by linarith only [he,tail_pos 3 z]⟩

lemma bounded (hs : s ≤ 36) : G s ≤ 37 := by
  have he := h.after hp hq ha hy (le_refl 36)
  rw [tailExp,sub_self,mul_zero,neg_zero,exp_zero] at he
  linarith only [he,h.increasing hp hs,sq_nonneg y]

end Cumulative

end Kpz.Profile.Painleve
