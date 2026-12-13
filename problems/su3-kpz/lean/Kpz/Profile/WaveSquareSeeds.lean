module

public import Kpz.Profile.WaveSquareAngles

/-!
# Averaging a moment bound over an auxiliary random input
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {f : Ω → ℝ} {R : ℝ} {k : ℕ}

lemma Control.pull {p : Ξ → Ω} (h : Control μ k f R) (hp : MeasurePreserving p ν μ)
    (hf : Measurable f) : Control ν k (f ∘ p) R := by
  have he : IdentDistrib p id ν μ := ⟨hp.measurable.aemeasurable,aemeasurable_id,by
    rw [hp.map_eq,Measure.map_id]⟩
  exact h.with_law (he.comp hf)

lemma Control.descend {p : Ξ → Ω} (h : Control ν k (f ∘ p) R)
    (hp : MeasurePreserving p ν μ) (hf : Measurable f) : Control μ k f R := by
  have he : IdentDistrib p id ν μ := ⟨hp.measurable.aemeasurable,aemeasurable_id,by
    rw [hp.map_eq,Measure.map_id]⟩
  exact h.with_law (he.comp hf).symm

theorem Control.auxiliary [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℝ} (hp : 0 < k) (hm : Measurable F)
    (ht : ∀ y, Control μ k (fun x => F (x,y)) R) :
    Control (μ.prod ν) k F R := by
  let Z := fun p => ‖F p‖^k
  have hn (p : Ω × Ξ) : 0 ≤ Z p := by unfold Z; positivity
  have hh : StronglyMeasurable Z := (hm.norm.pow_const k).stronglyMeasurable
  have hi : Integrable Z (μ.prod ν) := by
    refine (integrable_prod_iff' hh.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y =>
      ((ht y).power hp).1, (integrable_const (R^k)).mono'
        hh.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
    filter_upwards with y
    simp only [Real.norm_of_nonneg (hn _),Real.norm_of_nonneg (integral_nonneg fun x => hn (x,y))]
    exact ((ht y).power hp).2
  obtain ⟨_,h₀⟩ := (ae_of_all ν (fun y => (ht y).nonneg)).exists
  refine Control.of_power hp h₀ hm.aestronglyMeasurable hi ?_
  rw [integral_prod_symm Z hi]
  simpa using integral_mono hi.integral_prod_right (integrable_const (R^k))
    (fun y => ((ht y).power hp).2)

end Kpz.Profile.UniformColour.Certificate.Square
