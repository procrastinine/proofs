module

public import Kpz.Profile.WaveSchurRealMoments

/-!
# Monotonicity and decay as the tilt grows

For nonnegative tilts the product decreases with the tilt. Its
primitive therefore lies below the primitive at zero. A bound by
the product at the same spatial point transfers pointwise decay to
the primitive.
-/

@[expose] public section

noncomputable section

open Set Real Filter
open scoped Topology

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s : ℝ}

lemma cap_zero {s : ℝ} : T.X 0 s = T.Y 0 s := by
  have h := T.pair (le_refl (0:ℝ))
  have h' : Lax T.q 0 (T.Y 0) (T.X 0) := by
    refine ⟨fun x => ?_,fun x => ?_,h.right,h.left,
      fun x => (h.ordered T.scalar le_rfl x).trans (h.growth x),?_⟩
    · simpa using h.second x
    · simpa using h.first x
    exact h.normal.congr (fun x => mul_comm _ _)
  exact congrFun (h.unique h' T.scalar).1 s

lemma P_antitone (s : ℝ) : AntitoneOn (fun y => T.P y s) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    ((T.continuous_X s).mul (T.continuous_Y s)) ?_ ?_
  · rw [interior_Ici]
    exact fun y hy => (T.dP hy s).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro y hy
  have hy' : 0 ≤ y := (mem_Ioi.mp hy).le
  have hp := T.pair hy'
  have hq := T.scalar.positive s
  rw [(T.dP hy s).deriv]
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (T.scalar.nonpos s)
    (sub_nonneg.mpr (pow_le_pow_left₀ (hp.right s) (hp.ordered T.scalar hy' s) 2))).trans
    (mul_nonneg hy' (mul_nonneg hq.le (by positivity))))

lemma P_cap (hy : 0 ≤ y) (s : ℝ) : T.P y s ≤ T.P 0 s :=
  T.P_antitone s le_rfl hy hy

lemma G_antitone (s : ℝ) : AntitoneOn (fun y => T.G y s) (Ici 0) := by
  intro x hx y hy hxy
  apply sub_nonneg.mp
  have h := (T.cumulative hx).left.sub (T.cumulative hy).left
  rw [sub_zero] at h
  exact left_limit (f:=fun z => T.G x z-T.G y z) (x:=s) h fun z _ => ⟨_,((T.cumulative hx).first z).sub ((T.cumulative hy).first z),
    sub_nonneg.mpr (T.P_antitone z hx hy hxy)⟩

lemma G_cap (hy : 0 ≤ y) (s : ℝ) : T.G y s ≤ T.G 0 s :=
  T.G_antitone s le_rfl hy hy

lemma G_le_product (hy : 0 ≤ y) (s : ℝ) : T.G y s ≤ T.P y s / (2*T.q s) := by
  have h := T.pair hy
  have hq := T.scalar.positive s
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hz := (T.cumulative hy).left.const_mul (2*T.q s)
  rw [mul_zero] at hz
  apply sub_nonneg.mp
  have he := hz.neg
  rw [neg_zero] at he
  apply le_of_tendsto he
  filter_upwards [eventually_le_atBot s] with t ht
  refine (show -(2*T.q s*T.G y t) ≤ T.P y t-2*T.q s*T.G y t by
    unfold P; linarith only [mul_nonneg (h.left t) (h.right t)]).trans ?_
  apply growing (f:=fun z => T.P y z-2*T.q s*T.G y z) ht
  intro z hz
  refine ⟨_,(h.product z).sub (((T.cumulative hy).first z).const_mul (2*T.q s)),?_⟩
  have hb := mul_le_mul_of_nonneg_right (T.scalar.decreasing hz.2)
    (add_nonneg (sq_nonneg (T.X y z)) (sq_nonneg (T.Y y z)))
  linarith only [hb,mul_nonneg hq.le (sq_nonneg (T.X y z - T.Y y z))]

lemma P_vanish (s : ℝ) : Tendsto (fun y => T.P y s) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy using
      mul_nonneg ((T.pair hy).left s) ((T.pair hy).right s)
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually (eventually_ge_atTop (3*s+6))]
    with y hy hb
  have hp := T.pair hy
  refine ((mul_le_of_le_one_right (hp.left s)
    (hp.small T.scalar hy s)).trans (hp.growth s)).trans (exp_le_exp.mpr ?_)
  unfold phase
  change 3*s+6 ≤ y^2 at hb
  linarith only [mul_le_mul_of_nonneg_right hb hy]

lemma G_vanish (s : ℝ) : Tendsto (fun y => T.G y s) atTop (𝓝 0) := by
  have ht := (T.P_vanish s).div_const (2*T.q s)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy using
      (T.cumulative hy).nonneg (T.pair hy) s
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy using T.G_le_product hy s

end Kpz.Profile.Painleve.Tilt
