import Kpz.ModeExclusion.Packet

/-!
# The two cubic cross terms

When a spin pulse is almost unchanged at ballistic scales, its
inner product with an orthogonal cubic pulse tends to zero. Both
time orderings follow from the same norm estimate.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

lemma packet_pair (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) [CompleteSpace H] {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (x y : ℝ) :
    ⟪U t (packet A d x),U 0 (packet B d y)⟫ =
      flat.sample (d*(x-y)) d (correlation U A B t) := by
  simpa only [zero_add] using packet_inner ha hb hc hd (s:=0) le_rfl ht x y

variable [CompleteSpace H] {f D : ℝ → ℝ} {c : ℝ}

theorem packet_agreement (ha : WhiteBlock A r M) (hc : Homogeneous U A A)
    (h : SpinScale (correlation U A A) f D) (hc' : 0 < c) (x : ℝ) :
    Tendsto (fun t => ‖U (c*t) (packet A t x) - U 0 (packet A t x)‖) atTop (𝓝 0) := by
  have hs := ha.bounded U
  have h₀ := (hs.static.sub (h.average hs hc')).const_mul 2
  rw [sub_self,mul_zero] at h₀
  have h₁ : Tendsto (fun t => ‖U (c*t) (packet A t x) - U 0 (packet A t x)‖^2)
      atTop (𝓝 0) := by
    refine h₀.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have e := packet_pair ha ha hc ht (t:=0) le_rfl x x
    rw [real_inner_self_eq_norm_sq,sub_self,mul_zero,LinearIsometry.norm_map] at e
    rw [norm_sub_sq_real,LinearIsometry.norm_map,LinearIsometry.norm_map,
      packet_pair ha ha hc ht (mul_pos hc' ht).le,sub_self,mul_zero,e]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h₁.sqrt

lemma packet_zero (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) (ho : ∀ x, ⟪A x,B 0⟫ = 0)
    {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    ⟪packet A d x,packet B d y⟫ = 0 := by
  have e := packet_pair ha hb hc hd (t:=0) le_rfl x y
  simpa only [correlation,LinearIsometry.inner_map_map,Pulse.sample,ho,integral_zero,
    mul_zero] using e

theorem spin_left (hr : 0 < r) (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) (ho : ∀ x, ⟪A x,B 0⟫ = 0)
    (hs : Homogeneous U A A) (h : SpinScale (correlation U A A) f D) (hc' : 0 < c)
    (x y : ℝ) :
    Tendsto (fun t => ⟪U (c*t) (packet A t x),U 0 (packet B t y)⟫)
      atTop (𝓝 0) := by
  have hp := (packet_agreement ha hs h hc' x).mul_const (Real.sqrt (M * flat.K * r))
  rw [zero_mul] at hp
  refine squeeze_zero_norm' ?_ hp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e : ⟪U 0 (packet A t x),U 0 (packet B t y)⟫ = 0 := by
    rw [LinearIsometry.inner_map_map]
    exact packet_zero ha hb hc ho ht _ _
  have hx := abs_real_inner_le_norm
    (U (c*t) (packet A t x) - U 0 (packet A t x)) (U 0 (packet B t y))
  rw [inner_sub_left,e,sub_zero] at hx
  rw [Real.norm_eq_abs]
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [LinearIsometry.norm_map]
  exact Real.le_sqrt_of_sq_le (packet_bound hb hr _ ht _)

theorem spin_right (hr : 0 < r) (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) (ho : ∀ x, ⟪A x,B 0⟫ = 0)
    (hs : Homogeneous U B B) (h : SpinScale (correlation U B B) f D) (hc' : 0 < c)
    (x y : ℝ) :
    Tendsto (fun t => ⟪U (c*t) (packet A t x),U 0 (packet B t y)⟫)
      atTop (𝓝 0) := by
  have hp := (packet_agreement hb hs h hc' y).const_mul (Real.sqrt (M * flat.K * r))
  rw [mul_zero] at hp
  refine squeeze_zero_norm' ?_ hp
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e : ⟪U (c*t) (packet A t x),U (c*t) (packet B t y)⟫ = 0 := by
    rw [LinearIsometry.inner_map_map]
    exact packet_zero ha hb hc ho ht _ _
  have hx := abs_real_inner_le_norm
    (U (c*t) (packet A t x)) (U (c*t) (packet B t y) - U 0 (packet B t y))
  rw [inner_sub_right,e,zero_sub,abs_neg] at hx
  rw [Real.norm_eq_abs]
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [LinearIsometry.norm_map]
  exact Real.le_sqrt_of_sq_le (packet_bound ha hr _ ht _)

lemma lag_pair (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (hc : Homogeneous U A B) (v : ℝ) (j : ℕ)
    (h : Tendsto (fun t => ⟪U (((j:ℝ)+1)*t) (packet A t (((j:ℝ)+1)*v)),
      U 0 (packet B t 0)⟫) atTop (𝓝 0)) :
    Tendsto (fun t => flat.lag (correlation U A B) v t j) atTop (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [packet_pair ha hb hc ht (by positivity),Pulse.lag]
  congr 1
  ring

end Kpz.ModeExclusion
