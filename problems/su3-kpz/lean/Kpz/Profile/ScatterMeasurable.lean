import Kpz.Profile.ScatterClassical

/-!
# Measurable parameters for classical plane costs

The real coordinates of each label are allowed to be measurable
functions on an arbitrary space. On the event of separated rapidities
these coordinates give a measurable map to a space where the cost has
already been shown to be measurable. The complementary event contributes
zero.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
  {Y : Type*} [MeasurableSpace Y] {s : Y → α → RowLabel}

lemma measurableSet_separated (hv : ∀ i, Measurable (fun y => (s y i).v)) (L : List α) :
    MeasurableSet {y | Separated (s y) L} := by
  induction L with
  | nil => simp [Separated]
  | cons i L ih =>
    have h : {y | Separated (s y) (i :: L)} =
        (⋂ j : {j // j ∈ L}, {y | (s y i).v ≠ (s y j.val).v}) ∩ {y | Separated (s y) L} := by
      ext y
      simp [Separated, List.pairwise_cons]
    rw [h]
    exact (MeasurableSet.iInter fun j : {j // j ∈ L} => (measurableSet_eq_fun (hv i) (hv j.val)).compl).inter ih

/-- Coordinates on a separated list. Each pair is a rapidity and a positive width. -/
abbrev Parameters (L : List α) :=
  {p : α → ℝ × ℝ // (∀ i, 0 < (p i).2) ∧ L.Pairwise (fun i j => (p i).1 ≠ (p j).1)}

def parameterLabels {L : List α} (p : Parameters L) (i : α) : RowLabel :=
  ⟨(p.val i).1, (p.val i).2, p.property.1 i⟩

variable (a : α → ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (L M : List α)

lemma measurable_planeCost (hv : ∀ i, Measurable (fun y => (s y i).v))
    (hr : ∀ i, Measurable (fun y => (s y i).r)) :
    Measurable (fun y => planeCost a q L M (s y)) := by
  let G := {y | Separated (s y) (L ++ M)}
  let coord (y : G) : Parameters (L ++ M) :=
    ⟨fun i => ((s y.val i).v, (s y.val i).r), fun i => (s y.val i).positive, y.property⟩
  have hc : Measurable coord :=
    (Measurable.of_eval fun i => ((hv i).prodMk (hr i)).comp measurable_subtype_coe).subtype_mk
  have h : Measurable (fun p : Parameters (L ++ M) => planeCost a q L M (parameterLabels p)) :=
    measurable_cost_separated a q L M
      (fun i => ((continuous_apply i).comp continuous_subtype_val).fst)
      (fun i => ((continuous_apply i).comp continuous_subtype_val).snd)
      (fun p => p.property.2)
  refine measurable_of_restrict_of_restrict_compl (measurableSet_separated hv (L ++ M))
    (h.comp hc) ?_
  have he : (Gᶜ : Set Y).domRestrict (fun y => planeCost a q L M (s y)) = fun _ => 0 := by
    funext y
    exact dite_eq_right (show ¬ Separated (s y.val) (L ++ M) from y.property)
  rw [he]
  exact measurable_const

end Kpz.Profile.Scatter
