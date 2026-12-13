module

public import Kpz.Profile.WaveSquareEdgeRotation

/-!
# Completing a pair of incoming edges

A joint law for analytic edges can be used on any probability space.
On almost every input there is a unique factored square. Its completion
is measurable and has the same law as the original square.
-/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory ProbabilityTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {μ : Measure (Table n)}

lemma completion_exists (n : ℕ) :
    ∃ F : Edge n × Edge n → Table n, Measurable F ∧
      ∀ A, A.Factorization → F (pair A) = A := by
  classical
  have : StandardBorelSpace (Table n) := standardBorel_of_polish
  let V := {A : Table n | A.Factorization}
  let f := fun x : V => pair x.val
  have hf : MeasurableEmbedding f := by
    have hi : Function.Injective f := fun x y he =>
      Subtype.ext (pair_injective x.property y.property he)
    refine ⟨hi,pair_measurable.comp measurable_subtype_coe,?_⟩
    intro B hB
    have hC := (MeasurableEmbedding.subtype_coe closed.measurableSet).measurableSet_image' hB
    rw [show f = pair ∘ Subtype.val from rfl,image_comp]
    exact hC.image_of_measurable_injOn pair_measurable
      (pair_injective.mono (fun _ ⟨x,_,he⟩ => he ▸ x.property))
  obtain ⟨F,hF,he⟩ := hf.exists_measurable_extend (g := fun x : V => x.val) measurable_subtype_coe
    (fun _ => inferInstance)
  exact ⟨F,hF,fun A hA => congrFun he (⟨A,hA⟩ : V)⟩

def completeSquare : Edge n × Edge n → Table n := (completion_exists n).choose

lemma completeSquare_measurable : Measurable (completeSquare (n:=n)) := (completion_exists _).choose_spec.1

lemma completeSquare_pair {A : Table n} (h : A.Factorization) : completeSquare (pair A) = A :=
  (completion_exists _).choose_spec.2 A h

lemma pair_preserving :
    MeasurePreserving pair μ (μ.map pair) := ⟨pair_measurable,rfl⟩

lemma completeSquare_preserving (h : ∀ᵐ A ∂μ, A.Factorization) :
    MeasurePreserving completeSquare (μ.map pair) μ := by
  refine ⟨completeSquare_measurable,?_⟩
  rw [Measure.map_map completeSquare_measurable pair_measurable,
    Measure.map_congr (show completeSquare ∘ pair =ᵐ[μ] id from h.mono fun A hA => completeSquare_pair hA),
    Measure.map_id]

lemma completeSquare_inputs (h : ∀ᵐ A ∂μ, A.Factorization) :
    ∀ᵐ z ∂μ.map pair, pair (completeSquare z) = z := by
  apply (ae_map_iff pair_measurable.aemeasurable
    (measurableSet_eq_fun (pair_measurable.comp completeSquare_measurable) measurable_id)).mpr
  exact h.mono fun A hA => congrArg pair (completeSquare_pair hA)

lemma starts_map [IsProbabilityMeasure μ] (hi : Starts μ) :
    μ.map pair = (μ.map (edge false false)).prod (μ.map (edge true false)) :=
  hi.map_prod_eq_prod_map_map (edge_continuous _ _).aemeasurable
    (edge_continuous _ _).aemeasurable

theorem completeSquare_of_inputs {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → Edge n × Edge n} (h : ∀ᵐ A ∂μ, A.Factorization)
    (hf : MeasurePreserving F ν (μ.map pair)) :
    MeasurePreserving (completeSquare ∘ F) ν μ ∧
      ∀ᵐ z ∂ν, (completeSquare (F z)).Factorization ∧ pair (completeSquare (F z)) = F z := by
  have he := (completeSquare_preserving h).comp hf
  exact ⟨he,(he.quasiMeasurePreserving.ae h).and (hf.quasiMeasurePreserving.ae (completeSquare_inputs h))⟩

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

