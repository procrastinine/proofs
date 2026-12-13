import Kpz.Headline.TraceShift
import Kpz.Headline.TraceJointField
import Kpz.Headline.TraceUndamped

/-!
# Physical cuts with their unit-time readings

The family of spatial cuts is unchanged except for a choice of
measurable representative of the unit-time phase. All translates
of the spatial coordinate are read on the same measure space.
-/

noncomputable section

open Real Matrix Filter MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate

lemma Translated.origin {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
    {d : ℕ} [NeZero d] [NeZero (d-1)]
    {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {C : Cutoff}
    (h : Translated D G C) : SpatialEstimate D G C := by
  have hd : translate D 0 = D := by cases D; simp [translate]
  have hg : shiftedField G 0 = G := by
    funext y i z
    simp [shiftedField]
  have hh := h 0
  rw [hd,hg] at hh
  exact hh

namespace Family

def Timed (B : Family) : Prop :=
  ∀ (d : ℕ) [NeZero d] [NeZero (d-1)], 2 ≤ d →
    ∃ G, Version (B.D d) (observed d) G ∧ Translated (B.D d) G smoothCutoff ∧
      TemporalEstimate (B.D d) G smoothCutoff

theorem timed : ∃ B : Family, B.Timed := by
  let A := spatial
  have h (d : ℕ) : ∃ w : PhysicalSpace d → ℝ, ∀ [NeZero d] [NeZero (d-1)], 2 ≤ d →
      ∃ G, Version (A.D d) (observed d) G ∧
        TemporalEstimate {A.D d with ω := w} G smoothCutoff := by
    by_cases hd : 2 ≤ d
    · let : NeZero d := ⟨by omega⟩
      let : NeZero (d-1) := ⟨by omega⟩
      obtain ⟨G,hG⟩ := (A.model d hd).version
      obtain ⟨w,_,hw⟩ := (A.model d hd).time hG smoothCutoff
      exact ⟨w,fun _ => ⟨G,hG,hw⟩⟩
    exact ⟨0,fun h => (hd h).elim⟩
  choose w hw using h
  let B := A.retime w
  refine ⟨B,?_⟩
  intro d _ _ hd
  obtain ⟨G,hG,hT⟩ := hw d hd
  have hG' : Version (B.D d) (observed d) G := ⟨hG.unit,hG.measurable,hG.agrees⟩
  exact ⟨G,hG',B.translated hd hG' smoothCutoff,hT⟩

variable {B : Family} {d : ℕ}

theorem Timed.finite (h : B.Timed) (d : ℕ) (hd : 2 ≤ d) : (B.D d).Finite := by
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨G,hG,_,ht⟩ := h d hd
  exact ht.finite (B.model d hd) hG

variable [NeZero d] [NeZero (d-1)]

theorem Timed.unit_time (h : B.Timed) (hd : 2 ≤ d) (x : ℝ) :
    Tendsto (fun e : ℝ => 2*classicalPhase (normalizedProbe (B.q d)) smoothCutoff e (-x) 1)
      (𝓝[>] 0) (𝓝 ((B.D d).limitNorm x ^ 2)) := by
  obtain ⟨G,hG,hs,ht⟩ := h d hd
  exact (B.model d hd).unit_time hG hs.origin ht x

theorem Timed.zero_time (h : B.Timed) (hd : 2 ≤ d) (x : ℝ) :
    Tendsto (fun e : ℝ => 2*classicalPhase (normalizedProbe (B.q d)) smoothCutoff e (-x) 0)
      (𝓝[>] 0) (𝓝 |x|) := by
  obtain ⟨G,hG,hs,ht⟩ := h d hd
  have m := B.model d hd
  have hh := m.phase_limit hG hs.origin ht x (Or.inl rfl)
  have hz : (fun y => phase (0*(B.D d).ω y)) = 1 := by
    funext y
    simp [phase]
  have hf : MemLp ((B.D d).space x-1) 2 (B.D d).ν := by
    rw [← neg_sub]
    exact (Clock.one_sample m.measurable m.scale m.cost 0 x).neg
  rw [hz,Clock.second_norm hf] at hh
  have he : (∫ y, ‖((B.D d).space x-1) y‖^2 ∂(B.D d).ν) = |x| := by
    rw [←(Clock.single_abs m.measurable m.scale m.cost x).2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [Pi.sub_apply,Pi.one_apply,Cut.space]
    rw [norm_sub_rev]
  rwa [he] at hh

end Family
end Kpz.Headline.Static
