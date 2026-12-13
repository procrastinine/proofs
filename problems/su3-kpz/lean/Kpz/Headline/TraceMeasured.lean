import Kpz.Profile.WavePhysical
import Kpz.LaxFamily.Exists
import Kpz.Headline.TraceReflectionLaw
import Kpz.Headline.TraceClassical
import Kpz.Headline.TraceScaleOrigin

/-!
# A symmetric realization of the physical spectral rows

A simultaneous sign change of the momentum and all the phases preserves
each rectangular distance and every annular row estimate. We use the
two orientations with equal weight before reconstructing the process
at arbitrary rapidity.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.LaxFamily Kpz.Transport Kpz.Rows.Gate
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {d n m : ℕ} [NeZero d] {S : Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {J : JointRows hS q Q κ}


namespace Reflection

variable {D : Cut Ω} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

def stack (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (y : Bool × Ω) (i : Fin (d-1)) (z : ℝ × ℝ) :=
  orient y.1 (F y.2 i z)

omit [MeasurableSpace Ω] [NeZero d] in
lemma stack_unit (hu : ∀ y i z, ‖F y i z‖ = 1) : ∀ y i z, ‖stack F y i z‖ = 1 :=
  fun y i z => (norm y.1 _).trans (hu y.2 i z)

omit [NeZero d] in
lemma stack_measurable (hm : ∀ i z, Measurable (fun y => F y i z)) :
    ∀ i z, Measurable (fun y => stack F y i z) := fun i z => orient_measurable (hm i z)

omit [MeasurableSpace Ω] [NeZero d] in
lemma stack_side (a : Fin m → Fin (d-1)) (r : Fin m → RowLabel) (L : List (Fin m))
    (y : Bool × Ω) : side (stack F) a r L y = orient y.1 (side F a r L y.2) := by
  simp [side,stack,map_list_prod,Function.comp_def]

lemma isometry (h : Isometry D F Q) (hu : ∀ y i z, ‖F y i z‖ = 1) :
    Isometry (cut D) (stack F) Q := by
  intro m a r L M hn hi hr
  obtain ⟨h₁,h₂⟩ := h m a r L M hn hi hr
  have he (y : Bool × Ω) : distance (stack F) a r L M y = distance F a r L M y.2 := by
    rw [distance_side (stack_unit hu) a r hn,distance_side hu a r hn,
      stack_side,stack_side,← map_sub,norm]
  obtain ⟨h₃,h₄⟩ := transfer he h₁
  exact ⟨h₃,h₄.trans h₂⟩

omit [NeZero d] in
lemma gram {L : ℝ} (h : Gram D F L) (hp : Measurable (D.p 0)) :
    Gram (cut D) (stack F) L := by
  intro K hK i z hz
  have hs : MeasurableSet (annulus D K) := hp.abs measurableSet_Ioc
  have hs' : MeasurableSet (annulus (cut D) K) := (signed_measurable hp).abs measurableSet_Ioc
  obtain ⟨h₁,h₂⟩ := h K hK i z hz
  rw [← integrable_indicator_iff hs] at h₁
  rw [← integral_indicator hs] at h₂
  rw [← integrable_indicator_iff hs',← integral_indicator hs']
  have he (y : Bool × Ω) :
      (annulus (cut D) K).indicator (fun x => 1-(stack F x i z).re) y =
      (annulus D K).indicator (fun x => 1-(F x i z).re) y.2 := by
    simp [Set.indicator,annulus,stack,cut,abs_signed,real]
  obtain ⟨h₃,h₄⟩ := transfer he h₁
  exact ⟨h₃,h₄.le.trans h₂⟩

end Reflection

open Angular.RankOne

abbrev PhysicalSpace (d : ℕ) := Bool × RowSpace d

variable [NeZero (d-1)]

/-- All the real rectangular tests and their spatial readout at one
dimension. No choice of time coordinate is required for these identities. -/
structure Model (D : Cut Ω) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (q : Matrix (Fin d) (Fin d) ℂ) : Prop where
  dimension : 2 ≤ d
  hermitian : q.IsHermitian
  traceless : trace q = 0
  nonzero : q ≠ 0
  moment : trace (normalizedProbe q * normalizedProbe q) = d
  finite : SFinite D.ν
  measurable : ∀ b, Measurable (D.p b)
  unit : ∀ y i z, ‖F y i z‖ = 1
  fixed : ∀ i z, Measurable (fun y => F y i z)
  isometry : Isometry D F (normalizedProbe q)
  gram : Gram D F (d/2)
  source : Source D (fun y => F y 0) (normalizedProbe q)
  generated : Generated D (fun y => F y 0)
  scalable : Scalable D (fun y => F y 0)
  cost : UnitCost D

namespace Model

variable {D : Cut Ω} {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} (h : Model D F q)
include h

theorem stationary : Stationary D (fun y => F y 0) := h.source.stationary h.generated

theorem scale : ScaleLaw D := h.source.scale h.generated h.scalable

theorem retime (w : Ω → ℝ) : Model {D with ω := w} F q :=
  ⟨h.dimension,h.hermitian,h.traceless,h.nonzero,h.moment,h.finite,h.measurable,
   h.unit,h.fixed,h.isometry,h.gram,
   ⟨h.source.regular,h.source.classical,h.source.symmetric,h.source.origin,
    h.source.measurable,h.source.nonzero⟩,h.generated,h.scalable,h.cost⟩

end Model

variable [IsMarkovKernel κ]

omit [NeZero (d-1)] in
lemma probe_trace (J : JointRows hS q Q κ) : trace (Q*Q) = (d:ℂ) := by
  have hc : conj (trace (Q*Q)) = trace (Q*Q) := by
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,J.hermitian.eq]
  apply Complex.ext
  · simpa using J.spectrum.trace_square J.hermitian
  · have he := congrArg Complex.im hc
    simp only [Complex.conj_im] at he
    rw [Complex.natCast_im]
    linarith


end Kpz.Headline.Static
