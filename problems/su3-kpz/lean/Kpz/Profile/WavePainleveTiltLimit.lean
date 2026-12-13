module

public import Kpz.Profile.WavePainleveTiltSlope

/-!
# The unweighted limit has slopes at most one and increasing secants
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

variable {x a b c : ℝ}

lemma A_limit (hy : y ∈ Icc (0:ℝ) 1) (ha : ReferenceIntegral 0 y a) :
    Tendsto (fun u => T.A u y) atTop (𝓝 a) := by
  obtain ⟨q,v,H,F,U,V,G,I,hq,hw,hl,hg,hi⟩ := ha
  obtain rfl := hq.unique T.scalar
  obtain ⟨rfl,rfl⟩ := hw.unique (Weight.one T.q)
  obtain ⟨rfl,rfl⟩ := hl.unique (T.pair hy.1) T.scalar
  have hp := T.cumulative hy.1
  obtain rfl := normalized_primitive (w:=fun s => T.X y s*T.Y y s)
    hg.first hp.first hg.left hp.left
  have ht := hi.right.sub (hi.left.comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  have hd (s : ℝ) : HasDerivAt I (T.G y s) s := by simpa using hi.first s
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((T.jointG u).integrable hu hy)
  unfold A
  rw [he]
  simp only [Function.comp_apply]
  ring

lemma slope_bound (hu : 36 ≤ u) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    T.A u y - T.A u x ≤ (1+2*tailExp 1 u)*(y-x) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,he⟩ := T.slope hu hx hy h
  rw [he]
  exact mul_le_mul_of_nonneg_right (T.B_upper hu ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩)
    (sub_nonneg.mpr h.le)

lemma secant_bound (hu : 36 ≤ u) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    y*(T.A u x-T.A u 0) ≤ x*(T.A u y-T.A u 0) + (x*(y-x))*(100*tailExp 1 u) := by
  rcases hx.eq_or_lt with rfl|hx'
  · simp
  rcases hxy.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,he⟩ := T.slope (x:=0) hu le_rfl (h.le.trans hy) hx'
  obtain ⟨w,hw,hf⟩ := T.slope hu hx hy h
  have hk := T.ordered hu hz.1 (hw.2.trans_le hy) (hz.2.trans hw.1).le
  have hn := mul_le_mul_of_nonneg_left hk (mul_nonneg hx (sub_nonneg.mpr h.le))
  linear_combination (y-x) * he - x * hf + hn

include T

theorem slope_limit (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (ha : ReferenceIntegral 0 x a) (hb : ReferenceIntegral 0 y b) : b ≤ a + (y-x) := by
  have ht := (T.A_limit ⟨hx.trans hxy,hy⟩ hb).sub (T.A_limit ⟨hx,hxy.trans hy⟩ ha)
  have hk := (tendsto_const_nhds (x:=(1:ℝ)) |>.add
    ((tail_limit (by norm_num : (0:ℝ)<1)).const_mul 2)).mul_const (y-x)
  have hh := le_of_tendsto_of_tendsto ht hk
    ((eventually_ge_atTop 36).mono (fun _ hu => T.slope_bound hu hx hy hxy))
  linarith only [hh]

theorem secant_limit (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (ha : ReferenceIntegral 0 x a) (hb : ReferenceIntegral 0 y b)
    (hc : ReferenceIntegral 0 0 c) : y*(a-c) ≤ x*(b-c) := by
  have ht := T.A_limit (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) 1) hc
  have hf := ((T.A_limit ⟨hx,hxy.trans hy⟩ ha).sub ht).const_mul y
  have hg := ((T.A_limit ⟨hx.trans hxy,hy⟩ hb).sub ht).const_mul x
  have hk := hg.add (((tail_limit (by norm_num : (0:ℝ)<1)).const_mul 100).const_mul (x*(y-x)))
  simpa using le_of_tendsto_of_tendsto hf hk
    ((eventually_ge_atTop 36).mono (fun _ hu => T.secant_bound hu hx hy hxy))

end Kpz.Profile.Painleve.Tilt
