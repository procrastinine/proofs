import Kpz.Defs

/-!
# Extending the law of two observations

Suppose the observations admit a joint density with respect to the
product of their laws. Pulling that density back to the two underlying
spaces preserves both full marginal laws. In particular, absolute
continuity on a compact observation interval suffices even when the
two paths themselves are sampled on the whole real line.
-/
noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace Kpz.ModeExclusion.DensityLift
variable {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure A} {Q : Measure B} {μ : Measure X} {ν : Measure Y}
    {f : A → X} {g : B → Y}

lemma pull {D : X → ℝ≥0∞} (hf : MeasurePreserving f P μ) (hD : Measurable D) :
    MeasurePreserving f (P.withDensity (D ∘ f)) (μ.withDensity D) := by
  refine ⟨hf.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs,← hf.map_eq,setLIntegral_map hs hD hf.measurable]
  rfl

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma first {D : X × Y → ℝ≥0∞} (hD : Measurable D) :
    ((μ.prod ν).withDensity D).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, D (x,y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs,← Set.prod_univ,setLIntegral_prod _ hD.aemeasurable,
    Measure.restrict_univ]

lemma first_pull {D : X × Y → ℝ≥0∞} (hf : MeasurePreserving f P μ)
    (hg : MeasurePreserving g Q ν) (hD : Measurable D)
    (h : ((μ.prod ν).withDensity D).map Prod.fst = μ) :
    MeasurePreserving Prod.fst ((P.prod Q).withDensity (D ∘ Prod.map f g)) P := by
  have hu : (fun x => ∫⁻ y, D (x,y) ∂ν) =ᵐ[μ] 1 := by
    rw [first hD] at h
    rw [← withDensity_eq_iff_of_sigmaFinite
      hD.lintegral_prod_right'.aemeasurable measurable_one.aemeasurable,withDensity_one]
    exact h
  refine ⟨measurable_fst,?_⟩
  rw [first (hD.comp (hf.prod hg).measurable)]
  have he : (fun x => ∫⁻ y, (D ∘ Prod.map f g) (x,y) ∂Q) =ᵐ[P] 1 := by
    filter_upwards [hf.quasiMeasurePreserving.ae hu] with x hx
    exact (hg.lintegral_comp (f:=fun y => D (f x,y)) (by fun_prop)).trans hx
  rw [withDensity_congr_ae he,withDensity_one]

lemma second_pull {D : X × Y → ℝ≥0∞} (hf : MeasurePreserving f P μ)
    (hg : MeasurePreserving g Q ν) (hD : Measurable D)
    (h : ((μ.prod ν).withDensity D).map Prod.snd = ν) :
    MeasurePreserving Prod.snd ((P.prod Q).withDensity (D ∘ Prod.map f g)) Q := by
  have hswap : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hs : MeasurePreserving Prod.swap (P.prod Q) (Q.prod P) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hn := pull hswap (hD.comp measurable_swap)
  have he : ((ν.prod μ).withDensity (D ∘ Prod.swap)).map Prod.fst = ν := by
    rw [← hn.map_eq,Measure.map_map measurable_fst measurable_swap]
    exact h
  exact (first_pull hg hf (hD.comp measurable_swap) he).comp
    (pull hs ((hD.comp measurable_swap).comp (hg.prod hf).measurable))

theorem coupling (hf : MeasurePreserving f P μ) (hg : MeasurePreserving g Q ν)
    {ρ : Measure (X × Y)} [IsProbabilityMeasure ρ]
    (ha : ρ ≪ μ.prod ν) (h₁ : ρ.map Prod.fst = μ) (h₂ : ρ.map Prod.snd = ν) :
    ∃ J : Measure (A × B), IsProbabilityMeasure J ∧ J ≪ P.prod Q ∧
      MeasurePreserving Prod.fst J P ∧ MeasurePreserving Prod.snd J Q ∧
      MeasurePreserving (Prod.map f g) J ρ := by
  let D := ρ.rnDeriv (μ.prod ν)
  have hd : Measurable D := Measure.measurable_rnDeriv _ _
  have he : (μ.prod ν).withDensity D = ρ := Measure.withDensity_rnDeriv_eq _ _ ha
  rw [← he] at h₁ h₂
  have hleft := first_pull hf hg hd h₁
  refine ⟨_,?_,withDensity_absolutelyContinuous _ _,hleft,second_pull hf hg hd h₂,?_⟩
  · constructor
    simpa [Measure.map_apply measurable_fst] using
      congrArg (fun M => M Set.univ) hleft.map_eq
  · rw [← he]
    exact pull (hf.prod hg) hd

/-- A conditional law of the first observation given the second. -/
def Conditional {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    (F : Ω → X) (G : Ω → Y) : Prop :=
  Measurable F ∧ Measurable G ∧
  ∃ K : ProbabilityTheory.Kernel Y X, ProbabilityTheory.IsMarkovKernel K ∧
    M.map (fun ω => (G ω,F ω)) = (M.map G).compProd K ∧
    ∀ᵐ y ∂M.map G, K y ≪ M.map F

theorem Conditional.lift {F : A → X} {G : A → Y} (h : Conditional P F G) :
    ∃ J : Measure (A × A), IsProbabilityMeasure J ∧ J ≪ P.prod P ∧
      MeasurePreserving Prod.fst J P ∧ MeasurePreserving Prod.snd J P ∧
      MeasurePreserving (Prod.map F G) J (P.map fun ω => (F ω,G ω)) := by
  obtain ⟨hF,hG,K,hK,he,hac⟩ := h
  have hμ : MeasurePreserving F P (P.map F) := ⟨hF,rfl⟩
  have hν : MeasurePreserving G P (P.map G) := ⟨hG,rfl⟩
  have hM : Measurable (fun ω => (F ω,G ω)) := hF.prodMk hG
  let : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (P.map fun ω => (F ω,G ω)) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  apply coupling hμ hν
  · have ha : P.map (fun ω => (G ω,F ω)) ≪ (P.map G).prod (P.map F) := by
      rw [he,← Measure.compProd_const]
      exact (Measure.absolutelyContinuous_of_eq rfl).compProd hac
    have hs := ha.map measurable_swap
    rw [Measure.prod_swap,Measure.map_map measurable_swap (hG.prodMk hF)] at hs
    exact hs
  · rw [Measure.map_map measurable_fst hM]; rfl
  · rw [Measure.map_map measurable_snd hM]; rfl

end Kpz.ModeExclusion.DensityLift
