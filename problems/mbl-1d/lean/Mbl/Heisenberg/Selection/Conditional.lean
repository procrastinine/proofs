module

public import Mbl.Intervals.Grouping

/-!
# Conditional probabilities for a family of local tests

A local upper bound is preserved when the observation region grows.
For rejected tests on disjoint subsets it multiplies, even after an
arbitrary observation outside the whole region.
-/

@[expose] public section
noncomputable section

namespace Mbl.Intervals.LocalUpper

open Finset MeasureTheory Mbl.Probability.Front

variable {Ω X I : Type*} [MeasurableSpace Ω] {σ : X → MeasurableSpace Ω}
    {P : Measure Ω} {U V : Set X} {E F : Set Ω} {p q : ℝ}

theorem enlarge (h : LocalUpper σ P U E p) (k : U ⊆ V) : LocalUpper σ P V E p :=
  fun B hb => h B (localSpace_mono (Set.compl_subset_compl.mpr k) _ hb)

theorem either (h : LocalUpper σ P U E p) (h' : LocalUpper σ P U F q) :
    LocalUpper σ P U (E ∪ F) (p+q) := by
  intro B hb
  rw [Set.union_inter_distrib_right,add_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (h B hb) (h' B hb))

theorem empty (hp : 0 ≤ p) : LocalUpper σ P U ∅ p := by
  intro B _
  rw [Set.empty_inter,measureReal_empty]
  exact mul_nonneg hp measureReal_nonneg

theorem union_const [Fintype I] {A : I → Set Ω} (h : ∀ i, LocalUpper σ P U (A i) p) :
    LocalUpper σ P U (⋃ i, A i) ((Fintype.card I : ℝ)*p) := by
  simpa [nsmul_eq_mul] using union (E := A) univ (fun _ => p) (fun i _ => h i)

theorem disjoint_inter [Fintype I] {A : I → Set Ω} {S : I → Set X}
    (hp : 0 ≤ p) (hm : ∀ i, MeasurableSet[localSpace σ (S i)] (A i))
    (hs : ∀ i, S i ⊆ U) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (h : ∀ i, LocalUpper σ P (S i) (A i) p) :
    LocalUpper σ P U (⋂ i, A i) (p ^ Fintype.card I) := by
  classical
  have aux (s : Finset I) : LocalUpper σ P U (⋂ i ∈ s, A i) (p ^ s.card) := by
    induction s using Finset.induction_on with
    | empty =>
      intro B _
      simp
    | @insert i s hi ih =>
      intro B hb
      have hB : MeasurableSet[localSpace σ (S i)ᶜ] ((⋂ j ∈ s, A j) ∩ B) := by
        let _ : MeasurableSpace Ω := localSpace σ (S i)ᶜ
        refine MeasurableSet.inter (s.measurableSet_biInter fun j hj => ?_)
          (localSpace_mono (Set.compl_subset_compl.mpr (hs i)) _ hb)
        have hji : j ≠ i := by rintro rfl; contradiction
        exact localSpace_mono (Set.subset_compl_iff_disjoint_right.mpr (hd j i hji)) _ (hm j)
      rw [set_biInter_insert,Set.inter_assoc,card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact (h i _ hB).trans (mul_le_mul_of_nonneg_left (ih _ hb) hp)
  simpa using aux univ

end Mbl.Intervals.LocalUpper
