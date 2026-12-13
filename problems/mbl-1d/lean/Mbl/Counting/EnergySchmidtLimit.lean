module

public import Mbl.Counting.EnergySchmidtWeak
public import Mbl.Counting.TwistLaw

/-!
# A positive fraction of low-entanglement quasimodes implies tight energy transfer

On the escape alternative, the probabilities of measurable events
supporting a positive density of such quasimodes tend to zero.
A positive upper probability therefore forces all-time tightness,
both in disorder mean and within almost every sample. The same test
allows a basis with only a mean residual bound. Measurable selection
of a quasimode basis is not required.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

open Mbl.Limits Mbl.Counting.Escape MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {V Ω : Type*} {l : Filter V} [l.IsCountablyGenerated] [l.NeBot]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a β b p : ℝ} {X : V → Ω → Box b}

/-- This condition concerns the existence of a basis within an event.
The basis, energy centers and selected columns may all vary with both
the disorder sample and the box. -/
def Witnesses (X : V → Ω → Box b) (a β : ℝ) (η : V → Ω → ℝ)
    (G : V → Set Ω) : Prop :=
  ∀ j, ∀ ω ∈ G j, Many (X j ω).H a β (η j ω) ∨ LargeMean (X j ω).H a (η j ω)

omit [l.NeBot] in
/-- Almost-sure decay rules out a sequence of events with persistent
positive probability. Only the events G themselves need be measurable. -/
theorem event_decay (hd : ∀ᵐ ω ∂μ, SchmidtDecay (fun j => X j ω) l)
    (ha : 0 < a) (hβ : 0 < β)
    {η : V → Ω → ℝ} (hη : ∀ᵐ ω ∂μ, Tendsto (fun j => η j ω) l (𝓝 0))
    {G : V → Set Ω} (hg : ∀ j, MeasurableSet (G j)) (hw : Witnesses X a β η G) :
    Tendsto (fun j => μ.real (G j)) l (𝓝 0) := by
  let f := fun j => (G j).indicator (fun _ => (1 : ℝ))
  have hm (j : V) : Measurable (f j) := measurable_const.indicator (hg j)
  have hb (j : V) (ω : Ω) : ‖f j ω‖ ≤ 1 := by
    by_cases h : ω ∈ G j <;> simp [f,h]
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) l (𝓝 0) := by
    filter_upwards [hd,hη] with ω hdω hηω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdω.excludes ha hβ hηω] with j hj
    exact (Set.indicator_of_notMem (fun h => hj (hw j ω h)) _).symm
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (F := f) (f := fun _ => (0 : ℝ)) (fun _ => 1)
    (Eventually.of_forall (fun j => (hm j).aestronglyMeasurable))
    (Eventually.of_forall (fun j => ae_of_all _ (hb j))) (integrable_const _) ht
  rw [integral_zero] at h
  exact h.congr' (Eventually.of_forall fun j => integral_indicator_one (hg j))

variable {E K F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace E] [SecondCountableTopology E] [BorelSpace E]
    [MeasurableSpace K] [SecondCountableTopology K] [BorelSpace K]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ν : ℝ → Measure ℝ} {U : ℝ → Dynamics E} {x : E} {S : K →L[ℝ] K} {v : K}
    {left : ℝ → K} {B : ℕ → ℝ → E} {test : ℝ → ℝ → K}
    {ρ : Ω → ℝ → Measure ℝ} [∀ ω t, IsProbabilityMeasure (ρ ω t)]
    {D : Ω → ℝ → Dynamics F} {y : F}
    (d : Twist.Rotation ν U x S v left B test)
    (hm : Measurable (Function.uncurry ρ))
    (he : ∀ t, ν t = μ.bind (fun ω => ρ ω t))
    (hy : ‖y‖ = 1)
    (hc : ∀ ω t c, (charFun (ρ ω t) c).re = (⟪y,(D ω c).U t y⟫_ℂ).re)
    (hvol : ∀ᵐ ω ∂μ, QuasimodeBox.Weak (fun j => (X j ω).toQuasimodeBox) l (ρ ω))

include d hm he hy hc hvol

/-- The escape branch forces decay of all positive Schmidt-weight
thresholds simultaneously. The alternative gives tightness of the
energy transfer for almost every sample, uniformly in time. -/
theorem schmidt_dichotomy :
    (retained ν = 0 ∧ SlidesOut ν ∧ ∀ᵐ ω ∂μ,
      SlidesOut (ρ ω) ∧ SchmidtDecay (fun j => X j ω) l) ∨
    (retained ν = 1 ∧ IsTightMeasureSet (Set.range ν) ∧
      ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ρ ω))) := by
  rcases d.quenched hm he hy hc with ⟨h₀,h₁,h₂⟩ | h
  · refine Or.inl ⟨h₀,h₁,?_⟩
    filter_upwards [h₂,hvol] with ω hω hv
    exact ⟨hω,decay_of_escape hv hω⟩
  · exact Or.inr h

/-- The positive-probability Schmidt criterion. It suffices that the
event probabilities are bounded below along a cofinal subsequence.
Both the error scale and the good columns can depend on disorder. -/
theorem tight_of_frequent (ha : 0 < a) (hβ : 0 < β) (hp : 0 < p)
    {η : V → Ω → ℝ} (hη : ∀ᵐ ω ∂μ, Tendsto (fun j => η j ω) l (𝓝 0))
    {G : V → Set Ω} (hg : ∀ j, MeasurableSet (G j)) (hw : Witnesses X a β η G)
    (hf : ∃ᶠ j in l, p ≤ μ.real (G j)) :
    retained ν = 1 ∧ IsTightMeasureSet (Set.range ν) ∧
      ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ρ ω)) := by
  rcases schmidt_dichotomy d hm he hy hc hvol with ⟨_,_,hd⟩ | h
  · have ht := event_decay (hd.mono fun _ h => h.2) ha hβ hη hg hw
    exact (hp.not_ge (ge_of_tendsto_of_frequently ht hf)).elim
  · exact h

end Mbl.Counting.EnergySchmidt
