import Kpz.ModeExclusion.Window

/-!
# The static scalar covariance from two exact identities

For the increment over each interval, only a block touching an
endpoint is left uncontrolled. As the interval length tends to
infinity, the boundary estimate identifies the covariance of a
spatial average from the complete and disjoint block cases.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H} {S : Submodule ℝ (Lp ℝ 2 μ)} {C : S → ℝ}
    {A : ℝ → H} {r M : ℝ}

structure LocalCovariance (A : ℝ → H) (r : ℝ) (J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H)
    (S : Submodule ℝ (Lp ℝ 2 μ)) (C : S → ℝ) : Prop where
  dense : Dense (S : Set (Lp ℝ 2 μ))
  nonzero : ∃ φ, C φ ≠ 0
  inside : ∀ (n : ℕ), 0 < n → ∀ (x y : ℝ), n*y ≤ x → x+r ≤ n*(y+1) →
    ∀ φ : S, Real.sqrt n * ⟪A x,J n (fixed (φ:Lp ℝ 2 μ) y)⟫ = C φ
  outside : ∀ (n : ℕ), 0 < n → ∀ (x y : ℝ), x+r ≤ n*y ∨ n*(y+1) ≤ x →
    ∀ φ : S, ⟪A x,J n (fixed (φ:Lp ℝ 2 μ) y)⟫ = 0

lemma packet_scalar (ha : WhiteBlock A r M) (d x : ℝ) (e : H) :
    ⟪packet A d x,e⟫ =
      ∫ u, Real.sqrt d * ⟪A (d*x+d*u),e⟫ ∂flat.μ := by
  rw [packet,real_inner_smul_left,integral_const_mul,real_inner_comm]
  simp_rw [real_inner_comm e (A _)]
  rw [integral_inner (flat.integrable_average ha (d*x) d)]
  rfl

theorem LocalCovariance.limit [SFinite μ] (h : LocalCovariance A r J S C)
    (ha : WhiteBlock A r M) (hr : 0 < r) :
    StaticCovariance (packet A) J S C := by
  refine ⟨h.dense,h.nonzero,fun φ x y => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (strip_limit (Real.sqrt M * ‖(φ:Lp ℝ 2 μ)‖) (C φ) r)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [packet_scalar ha]
  let g := fun u : ℝ => Real.sqrt n *
    ⟪A (n*x+n*u),J n (fixed (φ:Lp ℝ 2 μ) y)⟫
  have hb (u : ℝ) : ‖g u‖ ≤ Real.sqrt n * (Real.sqrt M * ‖(φ:Lp ℝ 2 μ)‖) := by
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_)
      (Real.sqrt_nonneg _)
    rw [LinearIsometry.norm_map,fixed,slab_norm]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (ha.bound _)) (norm_nonneg _)
  have hm : Integrable g flat.μ := by
    refine Integrable.of_bound ?_ _ (Eventually.of_forall hb)
    have hA := ha.continuous
    exact (show Continuous g by unfold g; fun_prop).aestronglyMeasurable
  refine boundary_strips (by positivity) hm hb ?_ ?_
  · intro u hu hu'
    apply h.inside n hn _ y _ _ φ
    · linarith [mul_le_mul_of_nonneg_left hu hp.le]
    · have e := mul_le_mul_of_nonneg_left hu' hp.le
      rw [mul_add _ (x+u),mul_div_cancel₀ _ hp.ne'] at e
      linarith
  · intro u hu
    have e : n*x+n*u+r ≤ n*y ∨ n*(y+1) ≤ n*x+n*u := by
      rcases hu with hu|hu
      · left
        have e := mul_le_mul_of_nonneg_left hu hp.le
        rw [mul_add _ (x+u),mul_div_cancel₀ _ hp.ne'] at e
        linarith
      · right
        linarith [mul_le_mul_of_nonneg_left hu hp.le]
    rw [h.outside n hn _ y e φ,mul_zero]

end Kpz.ModeExclusion
