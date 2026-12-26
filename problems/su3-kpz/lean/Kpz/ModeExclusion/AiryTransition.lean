import Kpz.ModeExclusion.BrownianLaw
import Kpz.ModeExclusion.HeightCompact

/-!
# The unit-time height as a measurable function of the initial path and sheet

We use the parabolically corrected sheet, so its contribution at
unit time is added directly to the initial height. For continuous
paths the supremum can be taken over the rationals. This gives a
measurable random function on the product of the two path spaces.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}

open Growth SpatialBrownian

namespace Height

variable {K : Ω → ℝ → ℝ → ℝ}

/-- The sheet is independent of the initial increments. At unit time
its sections, with the parabola added back, have a uniform tenth
moment bound for the supremum on each unit interval. -/
structure AiryTransition (μ : Measure Ω) (H : ℝ → Ω → ℝ → ℝ)
    (K : Ω → ℝ → ℝ → ℝ) : Prop where
  measurable : Measurable K
  independent : IndepFun (initialPath H) K μ
  sections : ∀ᵐ ω ∂μ, (∀ z, Continuous (fun y => K ω y z)) ∧ Quadrangle (K ω)
  formula : ∀ᵐ ω ∂μ, ∀ z, IsLUB (Set.range fun y => initialPath H ω y + K ω y z)
    (H 1 ω z - H 0 ω 0)
  moments : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ,
    UnitControl μ (fun ω s => K ω (z+s) z + s^2) C

def evolve (p : (ℝ → ℝ) × (ℝ → ℝ → ℝ)) (z : ℝ) :=
  ⨆ q : ℚ, p.1 (q:ℝ) + p.2 (q:ℝ) z

lemma measurable_evolve : Measurable evolve := by
  unfold evolve
  apply Measurable.of_eval
  intro z
  apply Measurable.iSup
  intro q
  fun_prop

private lemma rational_sup {f : ℝ → ℝ} (hc : Continuous f)
    (hb : BddAbove (Set.range f)) :
    IsLUB (Set.range f) (⨆ q : ℚ, f (q:ℝ)) := by
  have hb' : BddAbove (Set.range fun q : ℚ => f (q:ℝ)) :=
    hb.mono (by rintro _ ⟨q,rfl⟩; exact ⟨_,rfl⟩)
  constructor
  · rintro _ ⟨x,rfl⟩
    have he : Set.range (fun q : ℚ => (q:ℝ)) ⊆ {y | f y ≤ ⨆ q : ℚ, f (q:ℝ)} := by
      rintro _ ⟨q,rfl⟩
      exact le_ciSup hb' q
    exact closure_minimal he (isClosed_le hc continuous_const) (Rat.denseRange_cast x)
  · intro u hu
    exact ciSup_le fun q => hu ⟨_,rfl⟩

omit [MeasurableSpace Ω] in
lemma initial_zero (ω : Ω) : initialPath H ω 0 = 0 := sub_self _

omit [IsProbabilityMeasure μ] in
lemma Scaling.initial (h : Scaling μ H) : SpatialBrownian μ (initialPath H) :=
  (h.brownian 0 le_rfl).pin (fun ω => H 0 ω 0)

omit [IsProbabilityMeasure μ] in
lemma AiryTransition.output (hk : AiryTransition μ H K) (h : Scaling μ H) :
    (fun ω => evolve (initialPath H ω,K ω)) =ᵐ[μ] fun ω z => H 1 ω z - H 0 ω 0 := by
  filter_upwards [h.initial.paths,hk.sections,hk.formula] with ω hb hs hf
  funext z
  exact (rational_sup (hb.add (hs.1 z)) (hf z).bddAbove).unique (hf z)

private lemma bounded_splice {b i : ℝ → ℝ} (hr : 0 ≤ r) (hb : Continuous b)
    (hi : Continuous i) : ∃ M : ℝ, ∀ y, splice r b i y ≤ b y + M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc 0 r)
    (show Continuous (fun t => i t - i 0 - b t) from
      (hi.sub continuous_const).sub hb).continuousOn
  refine ⟨M,fun y => ?_⟩
  have he : i (clip r y) - i 0 - b (clip r y) ≤ M :=
    hM ⟨_,clip_mem hr y,rfl⟩
  unfold splice outerPart innerPart
  linarith

def resampled (H : ℝ → Ω → ℝ → ℝ) (r : ℝ) (p : Ω × Ω) :=
  splice r (initialPath H p.1) (initialPath H p.2)

def evolved (H : ℝ → Ω → ℝ → ℝ) (K : Ω → ℝ → ℝ → ℝ) (r : ℝ) (p : Ω × Ω) :=
  evolve (resampled H r p,K p.1)

omit [IsProbabilityMeasure μ] in
lemma Scaling.resampled_paths (h : Scaling μ H) (r : ℝ) :
    ∀ᵐ p ∂μ.prod μ, Continuous (resampled H r p) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.initial.paths,
    Measure.quasiMeasurePreserving_snd.ae h.initial.paths] with p h₁ h₂
  exact continuous_splice r h₁ h₂

omit [IsProbabilityMeasure μ] in
theorem AiryTransition.resampled_formula (hk : AiryTransition μ H K) (h : Scaling μ H)
    (hr : 0 ≤ r) (x : ℝ) : ∀ᵐ p ∂μ.prod μ,
    Transition (resampled H r p) (K p.1) (evolved H K r p) x r ∧ Quadrangle (K p.1) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.initial.paths,
    Measure.quasiMeasurePreserving_snd.ae h.initial.paths,
    Measure.quasiMeasurePreserving_fst.ae hk.sections,
    Measure.quasiMeasurePreserving_fst.ae hk.formula] with p h₁ h₂ hs hf
  obtain ⟨M,hM⟩ := bounded_splice hr h₁ h₂
  refine ⟨fun z _ => rational_sup ((continuous_splice r h₁ h₂).add (hs.1 z)) ?_,hs.2⟩
  refine ⟨H 1 p.1 z - H 0 p.1 0 + M,?_⟩
  rintro _ ⟨y,rfl⟩
  have hy : initialPath H p.1 y + K p.1 y z ≤ H 1 p.1 z - H 0 p.1 0 :=
    (hf z).1 ⟨y,rfl⟩
  change splice r (initialPath H p.1) (initialPath H p.2) y + K p.1 y z ≤ _
  linarith [hM y]

end Height

end Kpz.ModeExclusion
