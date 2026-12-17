import Kpz.ModeExclusion.Cubic

/-!
# The scalar projection forces a fourth-cumulant signal

For a Gaussian spin block, write Z, Q and U for the first three
Hermite polynomials. The last two sections control all the terms
other than Q in the fourth cumulant. A nonzero scalar projection
of Q forces logarithmic growth in a sum over time lags.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

structure BlockField (U : ℝ → H →ₗᵢ[ℝ] H) (W : Triple H r M) (F : Kernel) : Prop where
  first : Homogeneous U W.Z W.Z
  second : Homogeneous U W.Q W.Q
  left : Homogeneous U W.Z W.U
  right : Homogeneous U W.U W.Z
  orthogonal : ∀ x, ⟪W.Z x,W.U 0⟫ = 0
  expansion : ∀ t, 0 < t → ∀ x, F t x =
    6*correlation U W.Q W.Q t x - 4*correlation U W.Z W.U t x -
    4*correlation U W.U W.Z t x - 12*correlation U W.Z W.Z t x ^ 2

variable {F : Kernel} {W : Triple H r M} {f D : ℝ → ℝ}

lemma WhiteBlock.cross_observed (ha : WhiteBlock A r M) (hb : WhiteBlock B r M)
    (U : ℝ → H →ₗᵢ[ℝ] H) (t : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω → ℝ} (hx : Measurable x) :
    Integrable (fun z => correlation U A B t (x z)) μ := by
  have hm : Measurable (correlation U A B t) := ((U t).continuous.comp ha.continuous |>.inner
    (continuous_const (y:=U 0 (B 0)))).measurable
  refine Integrable.of_bound (hm.comp hx).aestronglyMeasurable M (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  nlinarith [ha.bound (x z),hb.bound 0,sq_nonneg (‖A (x z)‖ - ‖B 0‖)]

namespace BlockField

variable (h : BlockField U W F)
include h

lemma orthogonal' (x : ℝ) : ⟪W.U x,W.Z 0⟫ = 0 := by
  have he := h.left 0 0 le_rfl le_rfl 0 x
  rw [correlation,zero_add,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
    h.orthogonal] at he
  rw [real_inner_comm]
  exact he

lemma sample_expansion {t : ℝ} (ht : 0 < t) (x d : ℝ) :
    flat.sample x d (F t) = 6*flat.sample x d (correlation U W.Q W.Q t) -
      4*flat.sample x d (correlation U W.Z W.U t) -
      4*flat.sample x d (correlation U W.U W.Z t) -
      12*flat.sample x d (fun y => correlation U W.Z W.Z t y ^ 2) := by
  let a := fun z : ℝ × ℝ => x + d*(z.1-z.2)
  have hm : Measurable a := by unfold a; fun_prop
  let ν := flat.μ.prod flat.μ
  have hq := W.second.cross_observed W.second U t (μ:=ν) hm
  have hl := W.first.cross_observed W.third U t (μ:=ν) hm
  have hr := W.third.cross_observed W.first U t (μ:=ν) hm
  have hb := W.first.bounded U
  have hz : Integrable (fun z => correlation U W.Z W.Z t (a z)^2) ν := by
    refine Integrable.of_bound (((hb.measured _ ht.le).comp hm).pow_const 2).aestronglyMeasurable
      (M^2) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb.bound _ ht.le _) _
  simp only [Pulse.sample,h.expansion _ ht]
  rw [integral_sub (((hq.const_mul 6).sub' (hl.const_mul 4)).sub' (hr.const_mul 4))
    (hz.const_mul 12),integral_sub ((hq.const_mul 6).sub' (hl.const_mul 4)) (hr.const_mul 4),
    integral_sub (hq.const_mul 6) (hl.const_mul 4)]
  simp only [integral_const_mul]
  ring

variable [CompleteSpace H]

theorem lag_error (hr : 0 < r) (hs : SpinScale (correlation U W.Z W.Z) f D)
    (v : ℝ) (j : ℕ) :
    Tendsto (fun t => flat.lag F v t j - 6*flat.lag (correlation U W.Q W.Q) v t j)
      atTop (𝓝 0) := by
  have hc : 0 < (j:ℝ)+1 := by positivity
  have hl := lag_pair W.first W.third h.left v j
    (spin_left hr W.first W.third h.left h.orthogonal h.first hs hc _ _)
  have hu := lag_pair W.third W.first h.right v j
    (spin_right hr W.third W.first h.right h.orthogonal' h.first hs hc _ _)
  have hz := hs.square (W.first.bounded U) hc (fun t => ((j:ℝ)+1)*t*v)
  have h0 := ((hl.const_mul (-4)).sub (hu.const_mul 4)).sub (hz.const_mul 12)
  simp only [mul_zero,sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pulse.lag,h.sample_expansion (mul_pos hc ht)]
  ring

end BlockField

end Kpz.ModeExclusion
