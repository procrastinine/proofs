import Kpz.Headline.TraceVersion
import Kpz.Profile.WaveUniformEffective
import Kpz.Profile.WaveUniformCutLaw

/-!
# Physical measures in all dimensions

The rectangular construction chooses the probe and a measure once
at every dimension. The choice of time coordinate can then be made
without changing any of the real row identities.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {d : ℕ} [NeZero d] {q Q : Matrix (Fin d) (Fin d) ℂ}
  {F G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

theorem Model.disk [NeZero (d-1)] (h : Model D F q) : Angular.CutLaw D d := by
  obtain ⟨_,hh,ht⟩ := normalize_probe h.hermitian h.traceless
  exact h.source.classical.cutLaw h.dimension h.source.regular hh ht h.moment
    h.source.origin h.stationary h.measurable

def observed (d : ℕ) : PhysicalSpace d → Fin (d-1) → ℝ × ℝ → ℂ :=
  Reflection.stack field

structure Family where
  D : ∀ d : ℕ, Cut (PhysicalSpace d)
  q : ∀ d : ℕ, Matrix (Fin d) (Fin d) ℂ
  model : ∀ (d : ℕ) [NeZero d] [NeZero (d-1)], 2 ≤ d → Model (D d) (observed d) (q d)
  realized : ∀ (d : ℕ) [NeZero d] [NeZero (d-1)], 2 ≤ d → Realized (D d) (q d)

namespace Family

theorem exists_family : Nonempty Family := by
  have h (d : ℕ) : ∃ (D : Cut (PhysicalSpace d)) (q : Matrix (Fin d) (Fin d) ℂ),
      ∀ [NeZero d] [NeZero (d-1)], 2 ≤ d → Model D (observed d) q ∧ Realized D q := by
    by_cases hd : 2 ≤ d
    · let : NeZero d := ⟨by omega⟩
      let : NeZero (d-1) := ⟨by omega⟩
      obtain ⟨D,q,hD⟩ := model_exists hd
      exact ⟨D,q,fun _ => hD⟩
    exact ⟨⟨0,0,0⟩,0,fun h => (hd h).elim⟩
  choose D q hD using h
  exact ⟨D,q,fun d _ _ hd => (hD d hd).1,fun d _ _ hd => (hD d hd).2⟩

def spatial : Family := Classical.choice exists_family

def retime (B : Family) (w : ∀ d, PhysicalSpace d → ℝ) : Family :=
  ⟨fun d => {B.D d with ω := w d},B.q,fun d _ _ hd => (B.model d hd).retime (w d),
    fun d _ _ hd => B.realized d hd⟩

variable (B : Family) {Z : ℝ → ℝ → ℝ}

lemma dimension {m : ℕ} (hm : Large (m:ℝ)) : 2 ≤ m := by
  exact_mod_cast (show (2:ℝ) ≤ m by linarith only [hm.ten])

theorem of_first_step
    (hf : ∀ m : ℕ, Large m → (B.D m).Finite)
    (ht : ∀ m : ℕ, Large m → Clock.FirstStep (B.D m) m)
    (hi : ∀ m : ℕ, Large m → Segment.IntermediateLaw (B.D m) m)
    (hs : Square B.D Z) : Effective B.D Z := by
  refine ⟨hf,ht,hi,?_,?_,?_,?_,hs⟩
  all_goals
    intro m hm
    have hd := dimension hm
    let : NeZero m := ⟨by omega⟩
    let : NeZero (m-1) := ⟨by omega⟩
    have h := B.model m hd
  · exact h.measurable
  · exact h.scale
  · exact h.cost
  · exact h.disk

theorem effective
    (ht : ∀ m : ℕ, Large m → Nonempty (Clock.Data (B.D m) m))
    (hi : ∀ m : ℕ, Large m → Segment.IntermediateLaw (B.D m) m)
    (hs : Square B.D Z) : Effective B.D Z := by
  have hf (m : ℕ) (hm : Large m) : (B.D m).Finite := by
    have hd := dimension hm
    let : NeZero m := ⟨by omega⟩
    let : NeZero (m-1) := ⟨by omega⟩
    exact (B.model m hd).cut_finite (ht m hm).some
  exact B.of_first_step hf (fun m hm => (ht m hm).some.accurate hm (hf m hm)) hi hs

end Family

end Kpz.Headline.Static

