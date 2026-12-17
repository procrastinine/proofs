import Kpz.ModeExclusion.Projection

/-!
# Transporting the static projection

It suffices to know the joint second moments of scalar test fields
on a dense subspace of the marks. Preservation of their norms then
upgrades the resulting weak information to strong transport of
each test in that subspace.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

variable [SFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H} {U : ℝ → H →ₗᵢ[ℝ] H} {M : ℝ}
    {S : Submodule ℝ (Lp ℝ 2 μ)} {Q : ℝ → ℝ → H} {C : S → ℝ}

/-- Unit interval version of the free transport formula. -/
def FreeTransport (U : ℝ → H →ₗᵢ[ℝ] H) (J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H)
    (w : Ω → ℝ) (S : Submodule ℝ (Lp ℝ 2 μ)) : Prop :=
  ∀ (i : ℕ) (φ ψ : S) (x y : ℝ), Tendsto (fun t : ℕ =>
      ⟪U ((i:ℝ)*t) (J t (fixed (φ:Lp ℝ 2 μ) x)),J t (fixed (ψ:Lp ℝ 2 μ) y)⟫)
    atTop (𝓝 (∫ z, (φ:Lp ℝ 2 μ) z * (ψ:Lp ℝ 2 μ) z *
      overlap (x-y-(i:ℝ)*w z) ∂μ))

def back (hw : Measurable w) (i : ℕ) (y : ℝ) (φ : Lp ℝ 2 μ) : MarkSpace μ :=
  slab φ (show Measurable (fun z => y+(i:ℝ)*w z) by fun_prop)

theorem FreeTransport.strong (h : FreeTransport U J w S) (hw : Measurable w)
    (hd : Dense (S : Set (Lp ℝ 2 μ))) (i : ℕ) (φ : S) (y : ℝ) :
    Tendsto (fun t => ‖J t (fixed (φ:Lp ℝ 2 μ) y) -
      U ((i:ℝ)*t) (J t (back hw i y (φ:Lp ℝ 2 μ)))‖) atTop (𝓝 0) := by
  let A := fun t => J t (fixed (φ:Lp ℝ 2 μ) y)
  let K := fun t : ℕ => (U ((i:ℝ)*t)).comp (J t)
  let B := back hw i y (φ:Lp ℝ 2 μ)
  have hA (t : ℕ) : ‖A t‖ = ‖(φ:Lp ℝ 2 μ)‖ := by
    rw [show A t = J t (fixed (φ:Lp ℝ 2 μ) y) from rfl,(J t).norm_map,fixed,slab_norm]
  have hB : ‖B‖ = ‖(φ:Lp ℝ 2 μ)‖ := slab_norm _ _
  have h₀ (ψ : S) (x : ℝ) : WeakAt A K B (fixed (ψ:Lp ℝ 2 μ) x) := by
    have he : ⟪B,fixed (ψ:Lp ℝ 2 μ) x⟫ =
        ∫ z, (ψ:Lp ℝ 2 μ) z * (φ:Lp ℝ 2 μ) z * overlap (x-y-(i:ℝ)*w z) ∂μ := by
      rw [real_inner_comm,show B = back hw i y (φ:Lp ℝ 2 μ) from rfl,
        back,fixed,slab_inner]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [show x-(y+(i:ℝ)*w z) = x-y-i*w z by ring]
    rw [WeakAt,he]
    exact (h i ψ φ x y).congr (fun t => real_inner_comm _ _)
  have h₁ : WeakAt A K B B :=
    weak_slab (fun t _ => le_of_eq (hA t)) hd h₀ (φ:Lp ℝ 2 μ) _
  rw [WeakAt,real_inner_self_eq_norm_sq,hB] at h₁
  have ht : Tendsto (fun t => ‖A t-K t B‖^2) atTop (𝓝 0) := by
    simp only [norm_sub_sq_real,hA,LinearIsometry.norm_map,hB]
    convert ((tendsto_const_nhds (x:=‖(φ:Lp ℝ 2 μ)‖^2)).sub
      (h₁.const_mul 2)).add_const (‖(φ:Lp ℝ 2 μ)‖^2) using 2
    ring
  change Tendsto (fun t => ‖A t-K t B‖) atTop (𝓝 0)
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

theorem static_back (hw : Measurable w) (ψ φ : Lp ℝ 2 μ) (v : ℝ) (i : ℕ) (y : ℝ) :
    ⟪fixed ψ (i*v),back hw i y φ⟫ = ⟪advected hw ψ v i,fixed φ y⟫ := by
  rw [fixed,back,advected,fixed,slab_inner,slab_inner]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [show (i:ℝ)*v-(y+i*w z) = i*(v-w z)-y by ring]

def evolving (U : ℝ → H →ₗᵢ[ℝ] H) (Q : ℝ → ℝ → H) (v t : ℝ) (i : ℕ) : H :=
  U (i*t) (Q t (i*v))

theorem StaticCovariance.projection (h : StaticCovariance Q J S C)
    (hQ : ∀ t, 0 < t → ∀ x, ‖Q t x‖ ≤ M)
    (hw : Measurable w) (hf : FreeTransport U J w S) :
    ∃ ψ : Lp ℝ 2 μ, ψ ≠ 0 ∧ ∀ v, Projects (fun t => evolving U Q v t) J (advected hw ψ v) := by
  obtain ⟨ψ,hψ,hs⟩ := h.vector hQ
  refine ⟨ψ,hψ,fun v i j => ?_⟩
  let A := fun t : ℕ => evolving U Q v t i
  have hA (t : ℕ) (ht : 0 < t) : ‖A t‖ ≤ M := by
    rw [show A t = U ((i:ℝ)*t) (Q t (i*v)) from rfl,(U _).norm_map]
    exact hQ t (by exact_mod_cast ht) _
  have h₀ (φ : S) (y : ℝ) : WeakAt A J (advected hw ψ v i) (fixed (φ:Lp ℝ 2 μ) y) := by
    let e := fun t => J t (fixed (φ:Lp ℝ 2 μ) y) - U ((i:ℝ)*t) (J t (back hw i y (φ:Lp ℝ 2 μ)))
    have he : Tendsto (fun t => ⟪A t,e t⟫) atTop (𝓝 0) := by
      have ht : Tendsto (fun t => M * ‖e t‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hf.strong hw h.dense i φ y).const_mul M
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht'
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hA _ ht') (norm_nonneg _))
    have h₁ : WeakAt (fun t => Q t (i*v)) J (fixed ψ (i*v))
        (back hw i y (φ:Lp ℝ 2 μ)) := hs _ _ _
    rw [WeakAt,static_back] at h₁
    rw [WeakAt]
    simpa only [e,A,evolving,inner_sub_right,LinearIsometry.inner_map_map,sub_add_cancel,
      zero_add] using he.add h₁
  exact weak_slab hA h.dense h₀ ψ _

end Kpz.ModeExclusion
