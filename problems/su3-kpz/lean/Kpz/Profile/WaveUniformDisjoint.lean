module

public import Kpz.Profile.WaveUniformAlong

/-!
# Independent data at disjoint lists

Two additional independent variables give the initial and final
bases. A function of one basis and the registers on one list is
independent of a function of the other basis and the other list.
The same fact applies to the list after any law-preserving change
of coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {X Y Z Ω α β : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

lemma permute_four (μ : Measure X) (ν : Measure Y) (ρ : Measure α) (σ : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    MeasurePreserving (fun x : (X × Y) × (α × β) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod σ)
  have h₂ := (measurePreserving_prodAssoc ν ρ σ).symm _
  have h₃ := (Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id σ)
  have h₄ := measurePreserving_prodAssoc ρ ν σ
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm _
  exact h₅.comp (((MeasurePreserving.id μ).prod (h₄.comp (h₃.comp h₂))).comp h₁)

lemma paired_independent {μ : Measure Ω} {ν : Measure X} {ρ : Measure α} {σ : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {b : Ω → X} {r : Ω → α} {s : Ω → β}
    (he : MeasurePreserving (fun ω => (b ω,r ω,s ω)) μ (ν.prod (ρ.prod σ)))
    {f : X → Y} {g : X → Z} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g ν) :
    IndepFun (fun ω => (f (b ω),r ω)) (fun ω => (g (b ω),s ω)) μ := by
  have hp : MeasurePreserving (fun x => (f x,g x)) ν ((ν.map f).prod (ν.map g)) :=
    ⟨hf.prodMk hg,hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable⟩
  have : IsProbabilityMeasure (ν.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure (ν.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let F := fun ω => (f (b ω),r ω)
  let G := fun ω => (g (b ω),s ω)
  have hh : MeasurePreserving (fun ω => (F ω,G ω)) μ
      (((ν.map f).prod ρ).prod ((ν.map g).prod σ)) :=
    (permute_four _ _ _ _).comp ((hp.prod (MeasurePreserving.id _)).comp he)
  have hF : MeasurePreserving F μ ((ν.map f).prod ρ) := measurePreserving_fst.comp hh
  have hG : MeasurePreserving G μ ((ν.map g).prod σ) := measurePreserving_snd.comp hh
  apply (indepFun_iff_map_prod_eq_prod_map_map hF.measurable.aemeasurable
    hG.measurable.aemeasurable).mpr
  rw [hF.map_eq,hG.map_eq]
  exact hh.map_eq

variable {ι : Type*}

def Supported (L : List ι) (f : (ι → X) × α → Y) : Prop :=
  ∀ (p q : ι → X) (U : α), (∀ i ∈ L, p i = q i) → f (p,U) = f (q,U)

variable {μ : Measure Ω} {ν : Measure X} {ρ : Measure α} {σ : Measure β}
  {L M : List ι} {f : (ι → X) × α → Y} {g : (ι → X) × β → Z}

lemma Supported.extend (h : Supported L f) (e : X) [DecidableEq ι] (hf : Measurable f) :
    ∃ T : (L.toFinset → X) × α → Y, Measurable T ∧
      ∀ p U, T (fun i : L.toFinset => p (i:ι),U) = f (p,U) := by
  let restore (p : L.toFinset → X) : ι → X :=
    fun i => if hi : i ∈ L.toFinset then p ⟨i,hi⟩ else e
  have hm : Measurable restore := by
    refine Measurable.of_eval fun i => ?_
    simp only [restore]
    split
    · exact measurable_pi_apply _
    exact measurable_const
  refine ⟨fun z => f (restore z.1,z.2),hf.comp ((hm.comp measurable_fst).prodMk measurable_snd),?_⟩
  intro p U
  exact h _ _ U fun i hi => by simp [restore,hi]

theorem Supported.independent [Fintype ι] [Nonempty X] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {p : Ω → ι → X} {r : Ω → α} {s : Ω → β}
    (hl : Supported L f) (hm : Supported M g) (hf : Measurable f) (hg : Measurable g)
    (hd : L.Disjoint M)
    (he : MeasurePreserving (fun ω => (p ω,r ω,s ω)) μ
      ((Measure.pi (fun _ : ι => ν)).prod (ρ.prod σ))) :
    IndepFun (fun ω => f (p ω,r ω)) (fun ω => g (p ω,s ω)) μ := by
  classical
  have hi := iIndepFun_pi (μ := fun _ : ι => ν) (X := fun _ => id) fun _ => aemeasurable_id
  have h : Disjoint L.toFinset M.toFinset := by simpa using hd
  have hu := hi.indepFun_finset _ _ h (fun i => measurable_pi_apply i)
  have hh := paired_independent he (Measurable.of_eval fun _ => measurable_pi_apply _)
    (Measurable.of_eval fun _ => measurable_pi_apply _) hu
  obtain ⟨u,hm₁,hu⟩ := hl.extend (Classical.arbitrary X) hf
  obtain ⟨v,hm₂,hv⟩ := hm.extend (Classical.arbitrary X) hg
  have hz := hh.comp hm₁ hm₂
  exact hz.congr (ae_of_all _ fun ω => hu (p ω) (r ω)) (ae_of_all _ fun ω => hv (p ω) (s ω))

end Kpz.Profile.UniformColour.Certificate.Angular
