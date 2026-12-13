import Kpz.Headline.TraceReflection
import Kpz.Headline.TraceDilation

/-!
# Spatial reconstruction with both orientations

The real readout from small positive products changes sign when all the
phases are conjugated. Thus the symmetric extension preserves both the
spatial reconstruction at one scale and its simultaneous version.
-/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Kpz.Headline.Static.Reflection

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}

lemma symmetric (μ : Measure Ω) (F : Ω → ℝ × ℝ → ℂ) : Symmetric (law μ) (field F) :=
  ⟨flip,flip_preserves μ,fun y z => neg y.1 (F y.2 z)⟩

lemma regular (h : Regular μ F) : Regular (law μ) (field F) := by
  refine ⟨fun y z => (norm y.1 _).trans (h.unit y.2 z),fun z => orient_measurable (h.measurable z),?_⟩
  intro r hr v
  have hv := h.continuous r hr v
  have he (b : ℝ) := transfer (f := fun y => ‖field F y (r,b)-field F y (r,v)‖^2)
    (fun y => by unfold field; rw [← map_sub,norm]) (hv.1 b)
  exact ⟨fun b => (he b).1,hv.2.congr' (.of_forall fun b => (he b).2.symm)⟩

lemma origin {n : ℕ} (h : Origin D F n) : Origin (cut D) (field F) n := by
  intro t ε ht he
  obtain ⟨m,r,k,hr,hk,hi,hb⟩ := h t ε ht he
  refine ⟨m,r,k,hr,hk,?_⟩
  have h' := transfer
    (f := fun y => ‖(∏ i, field F y (r i,0)^k i)-phase (t*(cut D).p 0 y)‖^2)
    (g := fun y => ‖(∏ i, F y (r i,0)^k i)-phase (t*D.p 0 y)‖^2)
    (fun y => ?_) hi
  · exact ⟨h'.1,h'.2.trans_le hb⟩
  · simp only [field,cut,mul_signed,phase_signed,← map_pow,← map_prod,← map_sub,norm]

omit [MeasurableSpace Ω] in
lemma read (A : Spatial.Sequence) (F : Ω → ℝ × ℝ → ℂ) (b : ℝ) (y : Bool × Ω) :
    A.read (field F) b y = signed y.1 (A.read F b y.2) := by
  rcases y with ⟨_|_,y⟩
  · exact A.limit_conj (signs F (A.labels b) y)
  rfl

lemma scalable (h : Scalable D F) : Scalable (cut D) (field F) := by
  intro c hc
  obtain ⟨A,ha,hb,h₁,h₂⟩ := h c hc
  refine ⟨A,ha,hb,?_,?_⟩
  · filter_upwards [pullback h₁] with y hy
    change _ = signed y.1 (D.p 0 y.2)
    rw [read,hy]
  · filter_upwards [pullback h₂] with y hy
    change _ = c^2*signed y.1 (D.p 0 y.2)
    rw [read,hy,mul_signed]

end Kpz.Headline.Static.Reflection
