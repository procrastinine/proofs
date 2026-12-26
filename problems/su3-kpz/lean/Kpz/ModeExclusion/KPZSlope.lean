import Kpz.ModeExclusion.OrientedSlope

/-!
# Stationary slopes and their countable independent sums

The stationary slope process and its height representation need not
be defined on the same probability space. To use the scalar test we
only compare the laws of individual changes in unit block charge.
Space and time scales, drift and orientation are chosen separately
for each component.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}


section

variable {Υ Ψ ι : Type*} [MeasurableSpace Υ] [MeasurableSpace Ψ]
    {ρ : Measure Υ} [IsProbabilityMeasure ρ] {ν : Measure Ψ}
    {Z : Process Υ} {Y : ι → Process Υ} {α : ι → ℝ} {V : Process Ψ}

/-- A stationary process of normalized unit increments with the
two-time laws of the KPZ fixed point. The external inputs on the
height side are stated in `Height.Scaling`, `Height.LocalAC` and
`Height.AiryTransition`. -/
structure KPZSlope (ρ : Measure Υ) (Z : Process Υ) : Prop where
  stationary : Stationary ρ Z 1
  law : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (H : ℝ → Ω → ℝ → ℝ) (K : Ω → ℝ → ℝ → ℝ) (a τ w : ℝ) (flip : Bool),
    0 < a ∧ 0 < τ ∧ Height.Scaling μ H ∧ Height.LocalAC μ H ∧ Height.AiryTransition μ H K ∧
    ∀ t, 0 < t → ∀ x, IdentDistrib (change Z t x)
      (change (Height.oriented H a τ w flip) t x) ρ μ

theorem Height.AiryTransition.slope {K : Ω → ℝ → ℝ → ℝ}
    (hk : Height.AiryTransition μ H K) (h : Height.Scaling μ H) (hac : Height.LocalAC μ H)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (w : ℝ) (flip : Bool) :
    KPZSlope μ (Height.oriented H a τ w flip) := by
  have hz := h.oriented_stationary ha hτ w flip
  refine ⟨hz,Ω,_,μ,inferInstance,H,K,a,τ,w,flip,ha,hτ,h,hac,hk,fun t ht x => ?_⟩
  exact IdentDistrib.refl (hz.centered ht x).fourth.aemeasurable

omit [IsProbabilityMeasure ρ] in
theorem KPZSlope.upper (hz : KPZSlope ρ Z) :
    UpperZero (spatial (statistic ρ (change Z))) := by
  obtain ⟨Ω,_,μ,_,H,K,a,τ,w,b,ha,hτ,h,hac,hk,he⟩ := hz.law
  have eq : spatial (statistic ρ (change Z)) =
      spatial (statistic μ (change (Height.oriented H a τ w b))) := by
    funext t n
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · simp [spatial]
    have e : statistic ρ (change Z) t = statistic μ (change (Height.oriented H a τ w b)) t :=
      funext fun x => same_cumulant (he t (by exact_mod_cast ht) x)
    rw [spatial,spatial,e]
  rw [eq]
  exact hk.oriented_upper h hac ha hτ w b

theorem IndependentSum.kpz_upper [Countable ι] (hi : IndependentSum ρ Y α ν V)
    (hs : Summable fun i => α i^2) (hy : ∀ i, KPZSlope ρ (Y i)) :
    UpperZero (sumTest (statistic ν V)) :=
  hi.nonpositive hs (fun i => (hy i).stationary) (fun i => (hy i).upper)

end

end Kpz.ModeExclusion
