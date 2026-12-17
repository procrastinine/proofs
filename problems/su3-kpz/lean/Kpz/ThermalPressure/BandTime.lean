import Kpz.ThermalPressure.BandPhase

/-!
# The vanishing leading coefficient and the size of the thermal multiplier
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {M A E : ℝ} {r : ℕ} {f : RowIndex d × ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {g : Ω → RowIndex d × ℝ → ℝ}

namespace BandBound

/-- A common multiplier estimate for the amplitude A. This can be a constant,
a gain of one inverse width, or a sum of the leading term and that gain. -/
theorem multiplier [IsFiniteMeasure μ] (h : BandBound M A r f)
    (hm : 2 ≤ M) (ha : 0 < A)
    (hg : Measurable (Function.uncurry g)) (hb : ∀ z x, |g z x| ≤ 1)
    (hs : ∀ᵐ x ∂rowMeasure d, (∫ z, g z x ^ 2 ∂μ) ≤
      E^2 * (width x.1 * (width x.1 + |x.2|))^2) :
    (∀ z, |Cut.weighted (rowMeasure d) f g z| ≤ (3*d*π)*A/M^(2+r)) ∧
    Integrable (fun z => Cut.weighted (rowMeasure d) f g z ^ 2) μ ∧
    (∫ z, Cut.weighted (rowMeasure d) f g z ^ 2 ∂μ) ≤
      (27*(d+1)*π*A*E/M^r)^2 :=
  ⟨h.supremum hm ha.le hb,h.second hm ha hg hb hs⟩

end BandBound

namespace WeightLaw
variable {F P : Family d} {J : ℂ}

theorem cancelled_envelope (h : WeightLaw P F r 0) (C : Cutoff) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 2 ≤ M → BandBound M (D/M) r (bandDensity P F r C M) := by
  obtain ⟨D,hD,hf⟩ := h.envelope C
  refine ⟨D,hD,fun M hm => ?_⟩
  simpa only [zero_mul,Complex.zero_re,sub_zero] using (hf M hm).2

/-- For the time coefficient, the error term is one power smaller than the term
proportional to the end coefficient. This remains valid at its zeros. -/
theorem time_size (h : WeightLaw P F 1 J) (C : Cutoff) (hd : 1 ≤ d) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 4 ≤ M →
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      {g : Ω → RowIndex d × ℝ → ℝ} {E : ℝ},
    Measurable (Function.uncurry g) → (∀ z x, |g z x| ≤ 1) →
    (∀ᵐ x ∂rowMeasure d, (∫ z, g z x ^ 2 ∂μ) ≤
      E^2 * (width x.1 * (width x.1 + |x.2|))^2) →
    let B := Cut.weighted (rowMeasure d) (bandDensity P F 1 C M) g
    (∀ z, |B z| ≤ (3*d*π)*D*(‖J‖/M^3+1/M^4)) ∧
    Integrable (fun z => B z ^ 2) μ ∧
    (∫ z, B z ^ 2 ∂μ) ≤
      (27*(d+1)*π*D*E*(‖J‖/M+1/M^2))^2 := by
  obtain ⟨D,hD,hf⟩ := sharp_envelope (j:=1) h C hd
  refine ⟨D,hD,?_⟩
  intro M hm Ω _ μ _ g E hg hb hs
  have hm' : 0 < M := by linarith
  obtain ⟨ht,hi,he⟩ := (hf M hm).multiplier (by linarith) (by positivity) hg hb hs
  refine ⟨fun z => (ht z).trans_eq ?_,hi,he.trans_eq ?_⟩
  · change (3*d*π)*(D*(‖J‖+1/M))/M^3 = _
    ring
  · change (27*((d:ℝ)+1)*π*(D*(‖J‖+1/M))*E/M^1)^2 = _
    ring

end WeightLaw

end Kpz.ThermalPressure
