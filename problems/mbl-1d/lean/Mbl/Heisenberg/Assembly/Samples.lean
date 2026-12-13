module

public import Mbl.Heisenberg.Assembly.Windows
public import Mbl.Heisenberg.Rotation.Probability

/-!
# Fields used to test a core

The active set asks for a clean adjacent cut on each available side.
The larger domain allows perturbations of the fields while the positions
of the cuts stay fixed. Neither set depends on the values of the middle
spins used as controls.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset MeasureTheory Mbl.Probability.Front Mbl.Intervals

variable {b : Grid} (w : Windows b) (u : ℝ) (k : ℤ) (i j : Fin w.t)

def active : Set Sample :=
  {ω | (∀ z ∈ w.fields k i j, |ω z| ≤ 1) ∧
       (1 < k → Clean (w.cut (k-1) i).sites 1 (2*(u^64)⁻¹) ω) ∧
       (k < b.n → Clean (w.cut k j).sites 1 (2*(u^64)⁻¹) ω)}

def domain : Set Sample :=
  {ω | (∀ z ∈ w.fields k i j, |ω z| ≤ 2) ∧
       (1 < k → ω ∈ (w.cut (k-1) i).domain u) ∧
       (k < b.n → ω ∈ (w.cut k j).domain u)}

lemma left_sites (h : 1 < k) : (w.cut (k-1) i).sites ⊆ w.fields k i j := by
  rw [fields,ite_eq_left h]
  exact subset_union_right.trans subset_union_left

lemma right_sites (h : k < b.n) : (w.cut k j).sites ⊆ w.fields k i j := by
  rw [fields,ite_eq_left h]
  exact subset_union_right

lemma core_fields : w.core k i j ⊆ w.fields k i j :=
  subset_union_left.trans subset_union_left

lemma controls_fields : w.controls k i j ⊆ w.fields k i j := by
  intro z hz
  simp only [controls,fields,Cut.mid,Cut.sites,cut_width] at hz ⊢
  split_ifs at * <;> simp at * <;> omega

lemma subset_fields : w.core k i j ∪ w.controls k i j ⊆ w.fields k i j :=
  union_subset (w.core_fields k i j) (w.controls_fields k i j)

lemma disjoint : Disjoint (w.core k i j) (w.controls k i j) := by
  apply disjoint_left.mpr
  intro z hz hc
  simp only [core,leftEnd,rightEnd,controls,Cut.mid,cut_width] at hz hc
  split_ifs at * <;> simp at * <;> omega

theorem active_measurable :
    MeasurableSet[localSpace field (w.fields k i j)] (w.active u k i j) := by
  let _ : MeasurableSpace Sample := localSpace field (w.fields k i j)
  simp only [active,Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · apply MeasurableSet.iInter
    intro z
    apply MeasurableSet.iInter
    intro hz
    have hm : Measurable (fun ω : Sample => ω z) := by
      intro E hE
      exact site_le_local (σ := field) (s := (w.fields k i j : Set ℤ)) (i := z) hz _
        ⟨E,hE,rfl⟩
    exact measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  · exact MeasurableSet.iInter fun h => localSpace_mono (w.left_sites k i j h) _
      (clean_measurable _ _ _)
  · exact MeasurableSet.iInter fun h => localSpace_mono (w.right_sites k i j h) _
      (clean_measurable _ _ _)

end Mbl.Heisenberg.Rotation.Windows
