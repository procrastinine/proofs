import Kpz.ThermalCurrent.VertexDifference

/-!
# Stopping the mixed expansion

A descending expansion stops as soon as J+1 distinct sites have been
marked. The sites strictly before the last marked site then remain
present without expansion. Thus the remainder is indexed by the
stopping position and J selected sites to its right.
-/

noncomputable section
open Finset Kpz.ThermalCurrent.Sparse

namespace Kpz.ThermalTransport.Difference

variable {ι W : Type} [LinearOrder ι] [AddCommGroup W] [Module ℂ W]
    {p : ι} {T : Finset ι} (B : Finset ι) (J : ℕ) (X : Finset ι → W)

def partialSum (T : Finset ι) :=
  ∑ S ∈ T.powerset, if S.card ≤ J then mixed B S X else 0

theorem partial_insert (hp : p ∉ T) :
    partialSum (insert p B) J X T =
      partialSum B J X (insert p T) +
        ∑ S ∈ T.powersetCard J, mixed B (insert p S) X := by
  rw [partialSum,partialSum,sum_powerset_insert hp,powersetCard_eq_filter,
    sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have h := notMem_mono (mem_powerset.mp hS) hp
  rw [mixed_insert _ h,card_insert_of_notMem h]
  rcases lt_trichotomy S.card J with hl|rfl|hg
  · simp only [ite_eq_left hl.le,ite_eq_left (by omega : S.card+1 ≤ J),ite_eq_right hl.ne]
    abel
  · simp only [ite_eq_left le_rfl,ite_eq_right (by omega : ¬ S.card+1 ≤ S.card),ite_true]
    abel
  · simp only [ite_eq_right (by omega : ¬ S.card ≤ J),
      ite_eq_right (by omega : ¬ S.card+1 ≤ J),ite_eq_right hg.ne',add_zero]

theorem expansion (T : Finset ι) :
    X (B ∪ T) = partialSum B J X T +
      ∑ i ∈ T, ∑ S ∈ (T.filter (i < ·)).powersetCard J,
        mixed (B ∪ T.filter (· < i)) (insert i S) X := by
  induction T using Finset.induction_on_min generalizing B with
  | empty => simp [partialSum,mixed_empty]
  | insert p T hp ih =>
    have h₀ : p ∉ T := fun h => lt_irrefl p (hp p h)
    have hl : (insert p T).filter (· < p) = ∅ := by
      ext i
      simp only [mem_filter,mem_insert,notMem_empty,iff_false]
      rintro ⟨rfl|hi,h⟩
      · exact lt_irrefl _ h
      · exact lt_asymm (hp _ hi) h
    have hr : (insert p T).filter (p < ·) = T := by
      ext i
      simp only [mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left (ne_of_gt h.2),fun h => ⟨.inr h,hp i h⟩⟩
    rw [show B ∪ insert p T = insert p B ∪ T by ext; simp,ih,partial_insert B J X h₀,
      sum_insert h₀,hl,hr,union_empty,add_assoc]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    rw [filter_insert,ite_eq_right (not_lt_of_ge (hp i hi).le),filter_insert,
      ite_eq_left (hp i hi),show B ∪ insert p (T.filter (· < i)) =
        insert p B ∪ (T.filter (· < i)) by ext; simp]

theorem by_size (T : Finset ι) :
    partialSum B J X T = ∑ m ∈ range (J+1), ∑ S ∈ T.powersetCard m, mixed B S X := by
  unfold partialSum
  simp_rw [powersetCard_eq_filter,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S.card ≤ J
  · rw [ite_eq_left h,sum_eq_single_of_mem S.card (mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl]
    · exact fun i _ hi => ite_eq_right hi.symm
  rw [ite_eq_right h]
  exact (sum_eq_zero fun i hi => ite_eq_right (by rw [mem_range] at hi; omega)).symm

theorem full [Fintype ι] [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι] :
    X univ = (∑ m ∈ range (J+1), ∑ S ∈ Bᶜ.powersetCard m, mixed B S X) +
      ∑ i ∈ Bᶜ, ∑ S ∈ (Ioi i \ B).powersetCard J,
        mixed (B ∪ Iio i) (insert i S) X := by
  have he := expansion B J X Bᶜ
  rw [union_compl,by_size] at he
  refine he.trans (congrArg (_ + ·) (sum_congr rfl fun i _ => ?_))
  rw [show Bᶜ.filter (i < ·) = Ioi i \ B by ext; simp [and_comm],
    show B ∪ Bᶜ.filter (· < i) = B ∪ Iio i by ext; simp; tauto]

end Kpz.ThermalTransport.Difference
