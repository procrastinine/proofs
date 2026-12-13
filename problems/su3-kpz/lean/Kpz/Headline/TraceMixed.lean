import Kpz.Headline.TracePoisson
import Kpz.Profile.ScatterGaugeLaw

/-!
# Signed measurements at several widths

One finite marked law records the signs and widths. Its generating
function determines the damped observable on the cut. Tagging and
adding two independent laws adds the exponents, even when the widths
of the two measurements differ.
-/

noncomputable section

open Real Matrix Filter MeasureTheory Set
open scoped Topology ComplexConjugate NNReal

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty X]
  {D : Cut Ω} {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ}
  {u v : SignedLaw X} {A P T A' P' T' : Ω → ℝ}


structure Measurement (u : SignedLaw X) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (A P T : Ω → ℝ) where
  index : X → Fin (d-1)
  G : Ω → X → ℂ
  heights : Measurable u.a
  widths : Measurable (fun x => (u.l x).r)
  rapidities : Measurable (fun x => (u.l x).v)
  active : MeasurableSet u.B
  sign : MeasurableSet u.P
  small : ∀ x, (u.l x).r ≤ 1
  id : ∀ x, u.a x = height (index x)
  diffuse : ∀ a : ℝ, (u.ρ.mass:ℝ)*(u.ρ.normalize : Measure X).real
    ((fun x => (u.l x).v) ⁻¹' {a}) = 0
  joint : Measurable (Function.uncurry G)
  unit : ∀ y x, ‖G y x‖ = 1
  skipped : ∀ x ∉ u.B, ∀ y, G y x = 1
  forward : ∀ x ∈ u.B, x ∈ u.P → ∀ y, G y x = F y (index x) ((u.l x).r,(u.l x).v)
  backward : ∀ x ∈ u.B, x ∉ u.P → ∀ y, G y x = conj (F y (index x) ((u.l x).r,(u.l x).v))
  exponent : ∀ y, (∫ s, sampleProduct (G y) s ∂sampleLaw u.ρ.mass u.ρ.normalize) =
    Complex.exp (-(A y:ℂ)+((T y:ℂ)-(P y:ℂ))*Complex.I)

namespace Measurement

variable (h : Measurement u F A P T)

/-- Superposing signed measurements adds the attenuations and the two
phase coordinates separately. -/
def both (g : Measurement v F A' P' T') :
    Measurement (u.both v) F (A+A') (P+P') (T+T') := by
  have hr : Measurable (fun z => ((u.both v).l z).v) := by
    change Measurable (fun z => (pair u.l v.l z).v)
    rw [pair_comp _ _ RowLabel.v]
    exact measurable_pair h.rapidities g.rapidities
  refine ⟨pair h.index g.index,fun y => pair (h.G y) (g.G y),
    measurable_pair h.heights g.heights,?_,hr,measurable_tags h.active g.active,
    measurable_tags h.sign g.sign,?_,?_,?_,?_,fun y => pair_unit (h.unit y) (g.unit y),
    ?_,?_,?_,?_⟩
  · change Measurable (fun z => (pair u.l v.l z).r)
    rw [pair_comp _ _ RowLabel.r]
    exact measurable_pair h.widths g.widths
  · rintro ⟨b,z⟩
    cases b
    · exact g.small z
    · exact h.small z
  · rintro ⟨b,z⟩
    cases b
    · exact g.id z
    · exact h.id z
  · intro a
    change ((merge u.ρ v.ρ).mass:ℝ)*((merge u.ρ v.ρ).normalize : Measure (Bool × X)).real _ = _
    rw [merge_measure _ _ (hr (measurableSet_singleton a))]
    exact (congrArg₂ (· + ·) (h.diffuse a) (g.diffuse a)).trans (add_zero _)
  · exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      measurable_const) (h.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      (g.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · rintro ⟨b,z⟩
    cases b
    · exact g.skipped z
    · exact h.skipped z
  · rintro ⟨b,z⟩
    cases b
    · exact g.forward z
    · exact h.forward z
  · rintro ⟨b,z⟩
    cases b
    · exact g.backward z
    · exact h.backward z
  · intro y
    have hm : Measurable (Function.uncurry (fun p : ℝ × Ω => h.G p.2)) :=
      h.joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hm' : Measurable (Function.uncurry (fun p : ℝ × Ω => g.G p.2)) :=
      g.joint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    refine (merge_product u.ρ v.ρ hm hm' (fun p => h.unit p.2) (fun p => g.unit p.2) (0,y)).trans ?_
    unfold meanProduct
    simp only [h.exponent,g.exponent,←Complex.exp_add,Pi.add_apply,Complex.ofReal_add]
    congr 1
    ring

lemma sample (s : Sample X) (y : Ω) :
    ‖1-sampleProduct (h.G y) s‖^2 =
      distance F (sampleMarks h.index s) (sampleMarks u.l s)
        (positiveList u.B u.P s) (negativeList u.B u.P s) y := by
  rw [distance,sampleProduct,←Fin.prod_univ_eq_prod_range]
  congr 3
  refine Finset.prod_congr rfl fun i _ => ?_
  let z := s.2 i.val
  by_cases hb : z ∈ u.B
  · by_cases hp : z ∈ u.P
    · simp only [mem_positiveList,mem_negativeList,sampleMarks,←show z = s.2 i.val from rfl,
        hb,hp,true_and,ite_true]
      exact h.forward z hb hp y
    · simp only [mem_positiveList,mem_negativeList,sampleMarks,←show z = s.2 i.val from rfl,
        hb,hp,true_and,not_false_eq_true,ite_false,ite_true]
      exact h.backward z hb hp y
  simp only [mem_positiveList,mem_negativeList,sampleMarks,←show z = s.2 i.val from rfl,
    hb,false_and,ite_false]
  exact h.skipped z hb y

include h in
theorem lists [NeZero d] (hi : Isometry D F Q) :
    Nonempty (Lists (Sample X) D A P T (u.cost Q)) := by
  refine ⟨⟨sampleLaw u.ρ.mass u.ρ.normalize,inferInstance,fun s y => sampleProduct (h.G y) s,
    classicalSample u.B u.P u.a u.l Q,joint_sampleProduct h.joint,
    fun s y => norm_sampleProduct (h.unit y) s,?_,rfl,?_,h.exponent⟩⟩
  · exact integrable_sample_cost
      (measurable_classicalSample h.active h.sign h.heights h.rapidities h.widths Q).aemeasurable
      (.of_forall fun s => classicalSample_size s le_rfl (fun _ => h.small _))
  filter_upwards [distinct_sample h.rapidities h.diffuse] with s hs
  have he : sampleMarks u.a s = height ∘ sampleMarks h.index s :=
    funext fun _ => h.id _
  simp only [h.sample,classicalSample,he]
  exact hi _ _ _ _ _ (signedLists_nodup _ _ s) hs fun _ => h.small _

end Measurement

end Kpz.Headline.Static
