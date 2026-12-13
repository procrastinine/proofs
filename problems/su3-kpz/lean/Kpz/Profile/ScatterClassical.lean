import Kpz.Profile.ScatterJoint
import Kpz.Profile.ScatterExteriorRegister

/-!
# A measurable classical cost for two lists

For a fixed order and fixed ranks, input planes are independent and
uniform on their Grassmannians. The cost is an integral of a squared
difference of charges. If two input rapidities coincide, assign zero
to the cost. This convention affects only a null set when the rapidity
law has a density.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
  (a : α → ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (L M : List α)

def orderPlanes (d : ℕ) [NeZero d] {s : α → RowLabel} (hs : Separated s (L ++ M)) :
    (α → Plane (Fin d)) → α → Plane (Fin d) :=
  (permute_exists (planeLaws d a) (planeLaws_invariant d a) (List.perm_append_comm) hs).choose

lemma orderPlanes_spec {s : α → RowLabel} (hs : Separated s (L ++ M)) :
    Reorders s (L ++ M) (M ++ L) (orderPlanes a L M d hs) :=
  (permute_exists (planeLaws d a) (planeLaws_invariant d a) List.perm_append_comm hs).choose_spec.1

open Classical in
def planeCost (s : α → RowLabel) : ℝ :=
  if hs : Separated s (L ++ M) then
    classicalCost (planeLaws d a) s q L M (orderPlanes a L M d hs)
  else 0

lemma planeCost_eq {s : α → RowLabel} (hs : Separated s (L ++ M)) :
    planeCost a q L M s = classicalCost (planeLaws d a) s q L M (orderPlanes a L M d hs) := by
  rw [planeCost, dite_eq_left hs]

lemma planeCost_nonneg (s : α → RowLabel) : 0 ≤ planeCost a q L M s := by
  unfold planeCost
  split
  · exact classicalCost_nonneg
  exact le_rfl

lemma planeCost_size {s : α → RowLabel} (hw : ∀ i, (s i).r ≤ 1) :
    |planeCost a q L M s| ≤ ((L.length + M.length : ℕ) * probeWeight q) ^ 2 / 2 := by
  unfold planeCost
  split
  · exact classicalCost_size (planeLaws_invariant _ _) ‹_› hw _ _
  rw [abs_zero]
  positivity

section ContinuousParameters

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {s : Y → α → RowLabel}

lemma measurable_cost_separated (hv : ∀ i, Continuous (fun y => (s y i).v))
    (hr : ∀ i, Continuous (fun y => (s y i).r)) (hs : ∀ y, Separated (s y) (L ++ M)) :
    Measurable (fun y => planeCost a q L M (s y)) := by
  let D := α → Plane (Fin d)
  let T (y : Y) := orderPlanes a L M d (hs y)
  have ht : Continuous (Function.uncurry T) :=
    varying_reorders hv hr hs (fun y => orderPlanes_spec a L M (hs y))
  have h' : ∀ i, Continuous fun p : Y × D => (s p.1 i).r := fun i => (hr i).comp continuous_fst
  have hc : Continuous fun p : Y × D =>
      (charge (s p.1) q L (T p.1 p.2) - charge (s p.1) q M p.2) ^ 2 :=
    ((varying_charge h' q L ht).sub (varying_charge h' q M continuous_snd)).pow 2
  simp_rw [fun y => planeCost_eq a q L M (hs y)]
  exact (hc.measurable.stronglyMeasurable.integral_prod_right'.measurable).div_const _

end ContinuousParameters

end Kpz.Profile.Scatter
