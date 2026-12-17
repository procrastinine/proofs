import Kpz.ModeExclusion.Weak

/-!
# Identifying the weak projection from one static covariance

Both time-zero and transported pulses are tested first against unit
intervals centered independently of the mark. The same density argument
extends both limits to intervals following their mark velocities.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}

variable [SFinite μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H} {A : ℕ → H} {B : MarkSpace μ} {M : ℝ}
    {S : Submodule ℝ (Lp ℝ 2 μ)}

def fixed (φ : Lp ℝ 2 μ) (y : ℝ) : MarkSpace μ :=
  slab φ (measurable_const (a:=y))

lemma fixed_inner (ψ φ : Lp ℝ 2 μ) (x y : ℝ) :
    ⟪fixed ψ x,fixed φ y⟫ = ⟪ψ,φ⟫ * overlap (x-y) := by
  rw [fixed,fixed,slab_inner,L2.inner_def,← integral_mul_const]
  simp [mul_comm]

lemma fixed_iso (J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H) (y : ℝ) (t : ℕ) :
    ∃ K : Lp ℝ 2 μ →ₗᵢ[ℝ] H, ∀ φ, K φ = J t (fixed φ y) :=
  ⟨(J t).comp (slabIso (measurable_const (a:=y))),fun _ => rfl⟩

theorem weak_slab (hA : ∀ t, 0 < t → ‖A t‖ ≤ M)
    (hd : Dense (S : Set (Lp ℝ 2 μ)))
    (h : ∀ (φ : S) (y : ℝ), WeakAt A J B (fixed (φ:Lp ℝ 2 μ) y))
    (ψ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a) :
    WeakAt A J B (slab ψ ha) := by
  have hc := weak_closed hA J B
  have h₁ (φ : Lp ℝ 2 μ) (y : ℝ) : WeakAt A J B (fixed φ y) := by
    have hs : IsClosed {u : Lp ℝ 2 μ | WeakAt A J B (fixed u y)} :=
      hc.preimage (slabIso (μ:=μ) (measurable_const (a:=y))).continuous
    exact closure_minimal (show (S:Set (Lp ℝ 2 μ)) ⊆ {u | WeakAt A J B (fixed u y)}
      from fun u hu => h ⟨u,hu⟩ y) hs (hd φ)
  have h₂ (b : SimpleFunc Ω ℝ) : WeakAt A J B (slab ψ b.measurable) := by
    obtain ⟨φ,e⟩ := slab_simple ψ b
    rw [e,WeakAt]
    simp only [map_sum,inner_sum]
    exact tendsto_finsetSum _ fun y _ => h₁ (φ y) y
  let b := SimpleFunc.approxOn a ha Set.univ 0 (Set.mem_univ _)
  refine hc.mem_of_tendsto (slab_tendsto (fun n => (b n).measurable) ha ψ ?_)
    (Eventually.of_forall fun n => h₂ _)
  intro x
  exact SimpleFunc.tendsto_approxOn ha (Set.mem_univ _) (by simp)

variable {Q : ℝ → ℝ → H}

/-- The static observable Q(t,x) uses spatial scale t and starts
at the physical point t x. -/
structure StaticCovariance (Q : ℝ → ℝ → H) (J : ℕ → MarkSpace μ →ₗᵢ[ℝ] H)
    (S : Submodule ℝ (Lp ℝ 2 μ)) (C : S → ℝ) : Prop where
  dense : Dense (S : Set (Lp ℝ 2 μ))
  nonzero : ∃ φ, C φ ≠ 0
  covariance : ∀ (φ : S) (x y : ℝ), Tendsto
    (fun t : ℕ => ⟪Q t x,J t (fixed (φ:Lp ℝ 2 μ) y)⟫) atTop (𝓝 (C φ * overlap (x-y)))

theorem StaticCovariance.vector {C : S → ℝ} (h : StaticCovariance Q J S C)
    (hQ : ∀ t, 0 < t → ∀ x, ‖Q t x‖ ≤ M) :
    ∃ ψ : Lp ℝ 2 μ, ψ ≠ 0 ∧ ∀ x (φ : Lp ℝ 2 μ) {a : Ω → ℝ} (ha : Measurable a),
      WeakAt (fun t => Q t x) J (fixed ψ x) (slab φ ha) := by
  choose K hK using fixed_iso J 0
  have h₀ (φ : S) :
      Tendsto (fun t : ℕ => ⟪Q t 0,K t (φ:Lp ℝ 2 μ)⟫) atTop (𝓝 (C φ)) := by
    simpa [hK,overlap] using h.covariance φ 0 0
  obtain ⟨ψ,hψ,e⟩ := weak_repr (A:=fun t => Q t 0) (fun t ht => hQ t (by exact_mod_cast ht) 0)
    K S C h₀ h.nonzero
  refine ⟨ψ,hψ,fun x φ a ha => weak_slab (fun t ht => hQ t (by exact_mod_cast ht) x) h.dense ?_ φ ha⟩
  intro u y
  rw [WeakAt,fixed_inner,← e]
  exact h.covariance u x y

end Kpz.ModeExclusion
