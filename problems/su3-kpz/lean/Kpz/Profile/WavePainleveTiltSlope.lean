module

public import Kpz.Profile.WavePainleveTiltIntegral

/-!
# Slope and curvature estimates independent of the spatial point
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

lemma Joint.horizontal {f : ℝ → ℝ → ℝ} (hf : Joint u f) (hy : y ∈ Icc (0:ℝ) 1) :
    ContinuousOn (f y) (Icc (-u) u) := by
  unfold Joint at hf
  exact hf.comp (f:=fun s => (s,y)) (by fun_prop) (fun _ hs => ⟨hs,hy⟩)

lemma B_upper (hu : 36 ≤ u) (hy : y ∈ Icc (0:ℝ) 1) :
    T.B u y ≤ 1+2*tailExp 1 u := by
  let f := fun s => T.P y s - 2*y*T.G y s
  have hl := T.pair hy.1
  have hg := T.cumulative hy.1
  have hd (s : ℝ) : HasDerivAt f (T.p y s - 2*y*T.P y s) s :=
    (hl.product s).sub ((hg.first s).const_mul (2*y))
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hi : (∫ s in -u..u, T.J y s) ≤ f u - f (-u) := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (by linarith)
      hf.continuousOn (fun s _ => (hd s).hasDerivWithinAt)
      (((T.jointJ u).horizontal hy).integrableOn_Icc) ?_
    exact fun s _ => sub_le_sub (T.R_le y s) le_rfl
  have hp : T.P y u ≤ 1 := hl.unit T.scalar u
  have hm := mul_le_mul_of_nonneg_left (hg.baseline hl T.scalar u) hy.1
  have hn := mul_le_mul (T.G_left hy.1 hu) hy.2 hy.1 (tail_pos 1 u).le
  dsimp [f] at hi
  unfold B
  linarith only [hi,hp,hm,hn,T.P_nonneg hy.1 (-u)]

lemma C_lower (hu : 36 ≤ u) (hy : y ∈ Icc (0:ℝ) 1) :
    -(100*tailExp 1 u) ≤ T.C u y := by
  have hd := T.edgeE hy.1
  have hf : Continuous (T.E y) := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hi : T.E y u - T.E y (-u) ≤ ∫ s in -u..u, T.K y s := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (by linarith)
      hf.continuousOn (fun s _ => (hd s).hasDerivWithinAt)
      (((T.jointK u).horizontal hy).integrableOn_Icc) ?_
    exact fun s _ => sub_le_self _ (mul_nonneg (by positivity) (T.p_nonneg y s))
  unfold C
  linarith only [hi,T.E_left hy hu,T.E_right hy hu]

lemma slope {x : ℝ} (hu : 36 ≤ u) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    ∃ z ∈ Ioo x y, T.A u y - T.A u x = T.B u z * (y - x) := by
  have hu' : 0 ≤ u := by linarith
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (T.A u) (T.B u) hxy
    ((T.A_continuous hu').mono (Icc_subset_Icc hx hy))
    (fun z hz => T.dA hu' ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩)
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

lemma ordered {x : ℝ} (hu : 36 ≤ u) (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    T.B u x ≤ T.B u y + 100*tailExp 1 u := by
  have h : T.B u x + 100*tailExp 1 u*x ≤ T.B u y + 100*tailExp 1 u*y := by
    apply growing (f:=fun z => T.B u z + 100*tailExp 1 u*z) hxy
    intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
    refine ⟨_,(T.dB (by linarith) hz').add ((hasDerivAt_id' z).const_mul (100*tailExp 1 u)),?_⟩
    linarith only [T.C_lower hu (Ioo_subset_Icc_self hz')]
  linarith only [h,mul_nonneg (tail_pos 1 u).le hx.le,
    mul_le_mul_of_nonneg_left hy.le (tail_pos 1 u).le]

end Kpz.Profile.Painleve.Tilt
