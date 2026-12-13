module

public import Kpz.Profile.WaveSquarePowers

/-!
# Moving spectral arguments

Adjoin a convergent deterministic parameter as a Dirac factor to the
probability law. The second moment argument then applies to any jointly
continuous observable. This gives locally uniform convergence of means.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetrizableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetrizableSpace Y] [SecondCountableTopology Y]
  {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
  {f : X → Y → ℂ} {z : ℕ → Y} {w : Y}

lemma moving_mean (ht : Tendsto μ atTop (𝓝 ν))
    (hz : Tendsto z atTop (𝓝 w)) (hc : Continuous (Function.uncurry f))
    (h : Powers μ (fun j x => f x (z j))) :
    Tendsto (fun j => ∫ x, f x (z j) ∂(μ j : Measure X)) atTop
      (𝓝 (∫ x, f x w ∂(ν : Measure X))) := by
  let ρ := fun j => (μ j).prod (diracProba (z j))
  let ρ₀ := ν.prod (diracProba w)
  have hl : Tendsto ρ atTop (𝓝 ρ₀) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (ht.prodMk_nhds ((continuous_diracProba.tendsto w).comp hz))
  have he (η : ProbabilityMeasure X) (y : Y) :
      (η.prod (diracProba y) : Measure (X × Y)) =
        (η : Measure X).map (fun x => (x,y)) := Measure.prod_dirac _
  have hF : Powers ρ (fun _ => Function.uncurry f) := by
    refine ⟨fun _ => hc.measurable,?_⟩
    intro k
    obtain ⟨C,hC⟩ := h.2 k
    refine ⟨C,?_⟩
    filter_upwards [hC] with j hj
    have hg : Measurable (fun x => ‖Function.uncurry f x‖^(2*k)) := (hc.norm.pow (2*k)).measurable
    simp only [ρ,he,integrable_map_measure hg.aestronglyMeasurable
      measurable_prodMk_right.aemeasurable,integral_map measurable_prodMk_right.aemeasurable
        hg.aestronglyMeasurable]
    exact hj
  have hf := Powers.mean hl hc hF
  simp only [ρ,ρ₀,he,integral_map measurable_prodMk_right.aemeasurable
    hc.aestronglyMeasurable] at hf
  exact hf

theorem uniform_mean (ht : Tendsto μ atTop (𝓝 ν)) (hc : Continuous (Function.uncurry f))
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ z : ℕ → Y,
      Powers (μ ∘ φ) (fun j x => f x (z j)))
    (h' : ∀ z : ℕ → Y, Powers (fun _ => ν) (fun j x => f x (z j))) :
    TendstoLocallyUniformly (fun j y => ∫ x, f x y ∂(μ j : Measure X))
      (fun y => ∫ x, f x y ∂(ν : Measure X)) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ,isOpen_univ.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro y _
  apply tendsto_of_seq_tendsto
  intro a ha
  have h₁ : Tendsto (fun j => (a j).1) atTop atTop := tendsto_fst.comp ha
  have h₂ : Tendsto (fun j => (a j).2) atTop (𝓝 y) := tendsto_snd.comp ha
  have hu := moving_mean (ht.comp h₁) h₂ hc (h _ h₁ _)
  have hv := moving_mean (μ := fun _ => ν) tendsto_const_nhds h₂ hc (h' _)
  exact (hv.prodMk_nhds hu).mono_right (nhds_le_uniformity _)

end Kpz.Profile.UniformColour.Certificate.Square.Disk
