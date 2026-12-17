import Kpz.ModeExclusion.Stationary

/-!
# An independent copy of the initial noise

The initial block is a factor of the input probability space. We
resample just this factor, keeping the remainder, including the sheet,
fixed. If changing the factor cannot affect the output on the common
good event, only twice the probability of its complement is lost.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

namespace Growth

omit [IsProbabilityMeasure μ] in
lemma resample_product {X : U × V → ℝ} {Y : V → ℝ} {W : Ω → ℝ}
    (h : IdentDistrib W (fun z => X z - Y z.2) μ (P.prod Q))
    (hx : HasLaw X (gaussianReal 0 r) (P.prod Q)) (hy : HasLaw Y (gaussianReal 0 r) Q)
    {E : Set (U × V)} (he : MeasurableSet E) {G : U × V → Prop}
    (hg : ∀ᵐ z ∂P.prod Q, z ∉ E → G z)
    (hs : ∀ (u : U) (a b : V), G (u,a) → G (u,b) → X (u,a) = X (u,b))
    {A C : ℝ} (ha : 0 ≤ A) (hc : A * (P.prod Q).real E ≤ C) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (_ : IsProbabilityMeasure ν)
      (X Y X' : Ω' → ℝ) (E : Set Ω'),
      IdentDistrib W (X-Y) μ ν ∧
      HasLaw X (gaussianReal 0 r) ν ∧ HasLaw Y (gaussianReal 0 r) ν ∧
      HasLaw X' (gaussianReal 0 r) ν ∧ IndepFun X' Y ν ∧
      MeasurableSet E ∧ (∀ᵐ ω ∂ν, ω ∉ E → X ω = X' ω) ∧ A * ν.real E ≤ 2*C := by
  let ν := (P.prod Q).prod Q
  let old : (U × V) × V → U × V := fun z => (z.1.1,z.2)
  let fresh : (U × V) × V → U × V := Prod.fst
  have ho : MeasurePreserving old ν (P.prod Q) :=
    (measurePreserving_fst (μ:=P) (ν:=Q)).prod (MeasurePreserving.id Q)
  have hf : MeasurePreserving fresh ν (P.prod Q) := measurePreserving_fst
  have hy' : MeasurePreserving (Prod.snd : (U × V) × V → V) ν Q := measurePreserving_snd
  let B := (old ⁻¹' E) ∪ (fresh ⁻¹' E)
  refine ⟨(U × V) × V,inferInstance,ν,inferInstance,X ∘ old,Y ∘ Prod.snd,X ∘ fresh,B,
    ?_,hx.comp ho.hasLaw,hy.comp hy'.hasLaw,hx.comp hf.hasLaw,
    indepFun_prod₀ hx.aemeasurable hy.aemeasurable,(ho.measurable he).union (hf.measurable he),
    ?_,?_⟩
  · let D := fun z : U × V => X z - Y z.2
    have hd : HasLaw D ((P.prod Q).map D) (P.prod Q) := ⟨h.aemeasurable_snd,rfl⟩
    exact h.trans (hd.identDistrib (hd.comp ho.hasLaw))
  · filter_upwards [ho.quasiMeasurePreserving.ae hg,hf.quasiMeasurePreserving.ae hg]
      with z hz hz' hb
    exact hs _ _ _ (hz (fun h₁ => hb (Or.inl h₁))) (hz' (fun h₂ => hb (Or.inr h₂)))
  · have hB : ν.real B ≤ (P.prod Q).real E + (P.prod Q).real E := by
      refine (measureReal_union_le _ _).trans (le_of_eq ?_)
      simp only [measureReal_def,ho.measure_preimage he.nullMeasurableSet,
        hf.measure_preimage he.nullMeasurableSet]
    exact (mul_le_mul_of_nonneg_left hB ha).trans (by linarith)

end Growth
end Kpz.ModeExclusion
