module

public import Kpz.Profile.WaveMomentumAverage
public import Kpz.Profile.WaveMomentumAnnuli

/-!
# Static observations from list products

The response at a fixed spatial offset uses a pair of lists with
different time coefficients. For each list law the averaged distance is
computed from a single complex expectation. The signed exponential formula and a
local estimate on the change of coordinates then give the static test.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {D : Cut Ω} {d x : ℝ} {H : Data D d} {Ψ : ℝ → ℝ → ℝ → ℝ}

/-- The same law is used for the product of phases and for the cost.
The phase identity concerns just the mean of the product. -/
structure Lists (X : Type*) [MeasurableSpace X] (D : Cut Ω) (a p w : Ω → ℝ) (z : ℝ) where
  law : Measure X
  probability : IsProbabilityMeasure law
  F : X → Ω → ℂ
  J : X → ℝ
  measurable : Measurable (Function.uncurry F)
  unit : ∀ s y, ‖F s y‖ = 1
  cost : Integrable J law
  value : (∫ s, J s ∂law) = z
  distance : ∀ᵐ s ∂law, Integrable (fun y => ‖1-F s y‖^2) D.ν ∧
    (∫ y, ‖1-F s y‖^2 ∂D.ν) = 2*J s
  generating : ∀ y, (∫ s, F s y ∂law) =
    Complex.exp (-(a y:ℂ)+((w y:ℂ)-(p y:ℂ))*Complex.I)

theorem Lists.average [SFinite D.ν] {a p w : Ω → ℝ} {z : ℝ}
    (L : Lists X D a p w z) :
    (∀ y, 0 ≤ a y) ∧ Integrable (fun y => damped (a y) (p y) (w y)) D.ν ∧
      (∫ y, damped (a y) (p y) (w y) ∂D.ν) = 2*z := by
  let _ := L.probability
  refine ⟨?_,?_⟩
  · intro y
    have hb : ‖∫ s, L.F s y ∂L.law‖ ≤ 1 := by
      apply (norm_integral_le_integral_norm _).trans
      simp [L.unit]
    rw [L.generating, Complex.norm_exp, Real.exp_le_one_iff] at hb
    simpa using hb
  rw [← L.value]
  apply average_lists L.measurable L.unit L.cost L.distance
  intro y
  have hf : Integrable (fun s => L.F s y) L.law :=
    (integrable_const (1:ℝ)).mono' (L.measurable.comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun s => (L.unit s y).le)
  refine (integral_re hf).trans ?_
  change (∫ s, L.F s y ∂L.law).re = _
  rw [L.generating,Complex.exp_re]
  simp
  rw [← Real.cos_neg (w y-p y),neg_sub]

theorem Green.of_lists {A : ℝ → ℝ → Ω → ℝ} {P T : ℝ → Ω → ℝ}
    (hb : ∀ t : ℝ, t = 0 ∨ t = 1 →
      LocalError D (fun e y => A e t y + |x*P e y-x*D.p 0 y| + |t*T e y-t*H.r e 0 y|))
    (hs : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ᶠ e : ℝ in 𝓝[>] 0,
      Nonempty (Lists X D (A e t) (fun y => x*P e y) (fun y => t*T e y) (Ψ e (-x) t))) :
    Nonempty (H.Green Ψ x) := by
  let _ := H.finite
  refine ⟨⟨P,T,A,hb,?_⟩⟩
  intro t ht
  filter_upwards [hs t ht] with e h
  exact h.some.average

end Kpz.Profile.UniformColour.Certificate.Clock.Data
