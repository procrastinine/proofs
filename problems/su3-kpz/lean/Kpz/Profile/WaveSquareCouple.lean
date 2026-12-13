module

public import Kpz.Profile.WaveSquareConcatenate

/-!
# The joint law for adding one independent interval

First condition on the row being added and the transverse edge. Either
transverse edge of that rectangle has the same marginal. Completing it
with the same independent row therefore produces two rectangles with
the old law. The original completion is independent of the added row.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk.Table

variable {n : ℕ} {e : Bool} {μ ν κ : Measure (Table n)} {ρ η β γ : Measure (Edge n)}

abbrev Coupling (n : ℕ) := Edge n × Table n

def order (e : Bool) (p : Edge n × Edge n) := if e then p.swap else p

def ordered (e : Bool) (A : Table n) := (edge e false A,edge (!e) false A)

def Paired (e : Bool) (μ : Measure (Table n)) (ρ β : Measure (Edge n)) :=
  MeasurePreserving (ordered e) μ (ρ.prod β)

def partialSquare (e o : Bool) (p : Coupling n) :=
  completeSquare (order e (p.1,edge (!e) o p.2))

def enlarged (e : Bool) (p : Coupling n) :=
  concatenate e (partialSquare e true p) p.2

lemma order_ordered (e : Bool) (A : Table n) : order e (ordered e A) = pair A := by
  cases e <;> rfl

lemma ordered_pair (e : Bool) (A : Table n) : order e (pair A) = ordered e A := by
  cases e <;> rfl

lemma order_twice (e : Bool) (p : Edge n × Edge n) : order e (order e p) = p := by
  cases e <;> rfl

lemma order_measurable (e : Bool) : Measurable (order (n:=n) e) := by
  cases e
  · exact measurable_id
  exact measurable_swap

lemma Paired.preserve (h : Paired e μ ρ β) :
    MeasurePreserving (order e) (ρ.prod β) (μ.map pair) := by
  have hm := order_measurable (n:=n) e
  refine ⟨hm,?_⟩
  rw [← h.map_eq,Measure.map_map hm h.measurable]
  exact congrArg (fun f => μ.map f) (funext (order_ordered e))

lemma partialSquare_projection (e o : Bool) (p : Coupling n)
    (h : pair (partialSquare e o p) = order e (p.1,edge (!e) o p.2)) :
    ordered e (partialSquare e o p) = (p.1,edge (!e) o p.2) := by
  rw [← ordered_pair,h,order_twice]

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
  [IsProbabilityMeasure β] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure β] in
lemma Paired.strip (h : Paired e μ ρ β) (hf : ∀ᵐ A ∂μ, A.Factorization)
    {o : Bool} (hb : MeasurePreserving (edge (!e) o) ν β) :
    MeasurePreserving (partialSquare e o) (ρ.prod ν) μ ∧
      (∀ᵐ p ∂ρ.prod ν, (partialSquare e o p).Factorization ∧
        ordered e (partialSquare e o p) = (p.1,edge (!e) o p.2)) := by
  have hp := h.preserve.comp ((MeasurePreserving.id ρ).prod hb)
  obtain ⟨hq,hq'⟩ := completeSquare_of_inputs hf hp
  exact ⟨hq,hq'.mono fun p hA => ⟨hA.1,partialSquare_projection e o p hA.2⟩⟩

lemma Paired.other (h : Paired e μ ρ β) :
    MeasurePreserving (edge (!e) false) μ β := measurePreserving_snd.comp h

lemma Paired.independent (h : Paired e μ ρ β) (hf : ∀ᵐ A ∂μ, A.Factorization)
    (k : Paired e ν η β) :
    MeasurePreserving (fun p => (partialSquare e false p,edge e false p.2))
      (ρ.prod ν) (μ.prod η) := by
  have hp := (completeSquare_preserving hf).comp h.preserve
  have ho := (MeasurePreserving.id ρ).prod (Measure.measurePreserving_swap.comp k)
  have ha := (measurePreserving_prodAssoc ρ β η).symm MeasurableEquiv.prodAssoc
  exact (hp.prod (MeasurePreserving.id η)).comp (ha.comp ho)

lemma partialSquare_measurable (e o : Bool) : Measurable (partialSquare (n:=n) e o) := by
  unfold partialSquare
  apply completeSquare_measurable.comp
  apply (order_measurable e).comp
  exact measurable_fst.prodMk ((edge_continuous (!e) o).measurable.comp measurable_snd)

lemma enlarged_measurable (e : Bool) : Measurable (enlarged (n:=n) e) := by
  change Measurable ((fun q : Table n × Table n => concatenate e q.1 q.2) ∘
    (fun p : Coupling n => (partialSquare e true p,p.2)))
  apply Measurable.comp (concatenate_continuous e).measurable
  exact (partialSquare_measurable e true).prodMk measurable_snd

theorem Paired.glue (h : Paired e μ ρ β) (hf : ∀ᵐ A ∂μ, A.Factorization)
    (k : Paired e ν η β) (hk : ∀ᵐ A ∂ν, A.Factorization)
    (hl : MeasurePreserving (edge (!e) true) ν β) (m : Paired e κ γ β)
    (hm : ∀ᵐ A ∂κ, A.Factorization)
    (ha : MeasurePreserving (fun p => appendEdge e p.1 p.2) (ρ.prod η) γ) :
    MeasurePreserving (enlarged e) (ρ.prod ν) κ := by
  have he := ((ha.prod (MeasurePreserving.id β)).comp
    ((measurePreserving_prodAssoc ρ η β).symm MeasurableEquiv.prodAssoc)).comp
      ((MeasurePreserving.id ρ).prod k)
  have hp := (completeSquare_preserving hm).comp (m.preserve.comp he)
  refine ⟨enlarged_measurable e,?_⟩
  rw [← hp.map_eq]
  apply Measure.map_congr
  filter_upwards [(h.strip hf hl).2,measurePreserving_snd.quasiMeasurePreserving.ae hk]
    with p hA hB
  have hc : (enlarged e p).Factorization := concat_factor hA.1 hB (congrArg Prod.snd hA.2)
  have hu : ordered e (enlarged e p) =
      (appendEdge e p.1 (edge e false p.2),edge (!e) false p.2) := by
    have h₁ : edge e false (partialSquare e true p) = p.1 := congrArg Prod.fst hA.2
    rw [ordered,enlarged,concat_along,concat_in,h₁]
  change enlarged e p = completeSquare (order e
    (appendEdge e p.1 (edge e false p.2),edge (!e) false p.2))
  rw [← hu,order_ordered,completeSquare_pair hc]

end Kpz.Profile.UniformColour.Certificate.Square.Disk.Table
