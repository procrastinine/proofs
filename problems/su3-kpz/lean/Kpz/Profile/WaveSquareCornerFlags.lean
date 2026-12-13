import Kpz.Profile.WaveSquareAdvance
import Kpz.Profile.WaveSquareAxisLaw
import Kpz.Profile.WaveSquareAxisSpin

/-!
# Transport of independent flags at a physical corner
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk Square.Disk.Table

variable {n : ℕ} [NeZero n] {t : ℝ}

private lemma axis_spin (ht : 0 ≤ t) (V : Rotation.Group n) :
    MeasurePreserving (Table.spin V.val) (axisLaw n t) (axisLaw n t) := by
  have H := square n ht
  rw [← (H.marginal (fun _ => ht) false false).map_eq]
  exact H.spin (fun _ => ht) false V

omit [NeZero n] in
def edgeMatrix (b : Bool) (z : ℂ) (E : Edge n) : Operator n :=
  if b then (value E z)ᴴ else value E z

omit [NeZero n] in
def edgeFlag (b : Bool) (z : ℂ) (p : Edge n × Rotation.Group n) :=
  advance (edgeMatrix b z p.1) p.2

omit [NeZero n] in
lemma edgeFlag_measurable (b : Bool) (z : ℂ) : Measurable (edgeFlag (n:=n) b z) := by
  have hc : Continuous (fun E : Edge n => value E z) :=
    value_continuous.comp (continuous_id.prodMk continuous_const)
  have he : Continuous (edgeMatrix (n:=n) b z) := by
    cases b
    · exact hc
    · exact hc.matrix_conjTranspose
  exact measurable_advance (fun i j => (he.matrix_elem i j).measurable.comp measurable_fst)
    measurable_snd

omit [NeZero n] in
lemma edgeFlag_rotate (b : Bool) (z : ℂ) (V U : Rotation.Group n)
    {E : Edge n} (h : Special (value E)) :
    edgeFlag b z (Table.spin V.val E,V*U) = V * edgeFlag b z (E,U) := by
  have hu : (value E z).det ≠ 0 := by rw [h.det]; exact one_ne_zero
  cases b
  · exact advance_rotate hu U V
  · simp only [edgeFlag,edgeMatrix,↓reduceIte,spin_value,conjTranspose_mul,
      conjTranspose_conjTranspose,← Matrix.mul_assoc]
    exact advance_rotate (det_adjoint hu) U V

theorem edgeFlag_law (ht : 0 ≤ t) (b : Bool) (z : ℂ) :
    MeasurePreserving (edgeFlag b z) ((axisLaw n t).prod (haar n)) (haar n) := by
  let ν := (axisLaw n t).prod (haar n)
  let μ := ν.map (edgeFlag b z)
  have hm := edgeFlag_measurable (n:=n) b z
  have hp : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,measure_univ]⟩
  have hi : μ.IsMulLeftInvariant := by
    constructor
    intro V
    have hV := measurePreserving_mul_left (haar n) V
    have hs := (axis_spin ht V).prod hV
    have he : (V * ·) ∘ edgeFlag b z =ᵐ[ν]
        edgeFlag b z ∘ Prod.map (Table.spin V.val) (V * ·) := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (axis_rowLaw n ht).special]
        with p hp
      exact (edgeFlag_rotate b z V p.2 hp).symm
    unfold μ
    rw [Measure.map_map hV.measurable hm,Measure.map_congr he,← Measure.map_map hm hs.measurable,
      hs.map_eq]
  have hh := Measure.haarMeasure_unique μ (whole n)
  have hu : μ (whole n) = 1 := measure_univ
  rw [hu,one_smul] at hh
  exact ⟨hm,hh⟩

section Product

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

private lemma middle (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun p : A × B × C => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc))

private lemma cross (μ : Measure A) (ν : Measure B) (ρ : Measure C) (η : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure η] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((μ.prod ν).prod (ρ.prod η)) ((μ.prod ρ).prod (ν.prod η)) :=
  ((measurePreserving_prodAssoc μ ρ (ν.prod η)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (middle ν ρ η)).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod η)))

end Product

abbrev Seeded (n : ℕ) := Table n × Rotation.Group n × Rotation.Group n

variable {T : Bool → ℝ}

def seeded (n : ℕ) [NeZero n] (T : Bool → ℝ) : Measure (Seeded n) :=
  (distribution n T : Measure (Table n)).prod ((haar n).prod (haar n))

instance prob_seeded : IsProbabilityMeasure (seeded n T) := by
  unfold seeded
  infer_instance

omit [NeZero n] in
def flags (o : Bool) (z y : ℂ) (p : Seeded n) :=
  (advance (p.1.read (!o) o z) p.2.1, advance (p.1.read o o y)ᴴ p.2.2)

lemma opposite (ht : ∀ b, 0 ≤ T b) (o : Bool) :
    MeasurePreserving (fun A => (Table.edge (!o) o A,Table.edge o o A))
      (distribution n T : Measure (Table n)) ((axisLaw n (T (!o))).prod (axisLaw n (T o))) := by
  have h := actual n ht
  have hi : IndepFun (Table.edge (!o) o) (Table.edge o o) (distribution n T : Measure (Table n)) := by
    cases o
    · exact h.independent.symm
    · obtain ⟨u,x,he,⟨m⟩⟩ := Mesh.exists_of_time n (T := T) ht
      have hm : SquareLaw (Mesh.length u x) (distribution n T) := by rw [he]; exact h
      exact independent_limit (edge_continuous false true) (edge_continuous true true)
        (fun j => m.independent j true) (m.converge hm)
  have h₁ := h.marginal ht (!o) o
  have h₂ := h.marginal ht o o
  exact ⟨h₁.measurable.prodMk h₂.measurable,
    (hi.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable).trans
      (by rw [h₁.map_eq,h₂.map_eq])⟩

theorem flags_law (ht : ∀ b, 0 ≤ T b) (o : Bool) (z y : ℂ) :
    MeasurePreserving (flags o z y) (seeded n T) ((haar n).prod (haar n)) :=
  ((edgeFlag_law (ht (!o)) false z).prod (edgeFlag_law (ht o) true y)).comp
    ((cross (axisLaw n (T (!o))) (axisLaw n (T o)) (haar n) (haar n)).comp ((opposite ht o).prod (MeasurePreserving.id _)))

theorem edge_seed (ht : ∀ b, 0 ≤ T b) (e o : Bool) :
    MeasurePreserving (fun p : Seeded n => (Table.edge e o p.1,p.2.1))
      (seeded n T) ((axisLaw n (T e)).prod (haar n)) :=
  ((actual n ht).marginal ht e o).prod measurePreserving_fst


end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
