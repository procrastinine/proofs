import Kpz.YangianBoundary.Perturbation
import Kpz.YangianBoundary.Gauge

/-!
# Ordered ordinary sites

The physical row uses the probe at site zero followed by every
other site in increasing order. Cutting its initial segment agrees
exactly with embedding the shorter row by the identity.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

def ordinaryPlan : Plan := fun _ => some 0

lemma ordinary_values (u : ℝ) : Plan.TwoValues ordinaryPlan u :=
  fun _ _ h => Or.inl (Option.some.inj h.symm)

lemma ordinary_spacing : Plan.Spacing ordinaryPlan 1 := by
  intro i _ j hj _
  exact ⟨j-1,le_rfl,by omega,rfl⟩

def plain (L : ℕ) [NeZero L] := Plan.word L ordinaryPlan

variable {L M : ℕ} [NeZero L] [NeZero M]

lemma plain_sites (L : ℕ) [NeZero L] : (nodes (plain L)).Nodup := Plan.word_distinct ..

lemma plain_start (L : ℕ) [NeZero L] :
    plain L = Plan.segment L ordinaryPlan 1 L := by
  rw [plain,Plan.word,← Plan.segment_split L ordinaryPlan (Nat.zero_le 1) (NeZero.pos L),
    Plan.segment_one,Plan.slot,dite_eq_right (by omega : ¬(0 < 0 ∧ 0 < L))]
  rfl

lemma plain_shifts (L : ℕ) [NeZero L] :
    (plain L).map Letter.shift = List.replicate (L-1) 0 := by
  have hl := NeZero.pos L
  have he : 1 + (List.replicate (L-1) (0:ℝ)).length = L := by simp; omega
  have e := Plan.segment_values (S := ordinaryPlan) (L := L) (by norm_num : 0 < 1)
    he.le (fun i hi hi' => by
      rw [List.getElem?_replicate,ite_eq_left (by omega : i-1 < L-1)]
      rfl)
  rwa [he,← plain_start] at e

omit [NeZero L] in
lemma ordinary_count {p : Fin L} (l : Word p) (h : ∀ a ∈ l, a.shift = 0) :
    ordinary l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [ordinary,ite_eq_left (h _ List.mem_cons_self),ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha)),
      List.length_cons,add_comm]

lemma plain_count (L : ℕ) [NeZero L] : ordinary (plain L) = L-1 := by
  have e := plain_shifts L
  have h (a) (ha : a ∈ plain L) : a.shift = 0 := by
    have hu := List.mem_map_of_mem (f := Letter.shift) ha
    rw [e] at hu
    exact (List.mem_replicate.mp hu).2
  rw [ordinary_count _ h,← List.length_map (f := Letter.shift),e,List.length_replicate]

def initial (h : L ≤ M) : Word (0:Fin M) :=
  (plain L).map (rename (Fin.castLEEmb h))

lemma rename_plain (h : L ≤ M) :
    initial h = Plan.segment M ordinaryPlan 0 L := by
  unfold initial
  erw [plain,Plan.word,Plan.segment,Plan.segment,List.map_filterMap]
  refine List.filterMap_congr fun i hi => ?_
  rw [List.mem_range'_1] at hi
  by_cases hn : 0 < i
  · rw [Plan.slot,Plan.slot,dite_eq_left (by omega : 0 < i ∧ i < L),
      dite_eq_left (by omega : 0 < i ∧ i < M)]
    rfl
  · simp [Plan.slot,hn]
    rfl

lemma plain_cut (h : L ≤ M) :
    plain M = initial h ++ Plan.segment M ordinaryPlan L M := by
  rw [rename_plain,Plan.segment_split M _ (Nat.zero_le _) h]
  rfl

abbrev liftSite (L : ℕ) : Fin L ↪ Fin (L+1) := ⟨Fin.succ,Fin.succ_injective _⟩

def raised (L : ℕ) [NeZero L] := (plain L).map (rename (liftSite L))

lemma raised_ne (L : ℕ) [NeZero L] : liftSite L 0 ≠ 0 := Fin.succ_ne_zero (0 : Fin L)

lemma raised_sites (L : ℕ) [NeZero L] : (nodes (raised L)).Nodup := by
  rw [raised,rename_nodes]
  exact (plain_sites _).map (liftSite L).injective

lemma raised_fresh (L : ℕ) [NeZero L] : 0 ∉ nodes (raised L) := by
  rw [raised,rename_nodes]
  intro h
  obtain ⟨i,_,hi⟩ := List.mem_map.mp h
  exact Fin.succ_ne_zero i hi

lemma raised_shifts (L : ℕ) [NeZero L] :
    (raised L).map Letter.shift = List.replicate (L-1) 0 := by
  rw [raised,rename_shifts,plain_shifts]

omit [NeZero L] [NeZero M] in
lemma renamed_count {p : Fin L} (f : Fin L ↪ Fin M) (l : Word p) :
    ordinary (l.map (rename f)) = ordinary l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,ordinary,ordinary,ih]
    rfl

def initialRaised (h : L ≤ M) : Word (liftSite M 0) :=
  (raised L).map (rename (Fin.castLEEmb (Nat.succ_le_succ h)))

lemma raised_cut (h : L ≤ M) :
    raised M = initialRaised h ++
      (Plan.segment M ordinaryPlan L M).map (rename (liftSite M)) := by
  rw [raised,plain_cut h,List.map_append]
  have e : (initial h).map (rename (liftSite M)) = initialRaised h := by
    unfold initial initialRaised raised
    erw [List.map_map,List.map_map]
    rfl
  rw [e]

end Kpz.Yangian.BoundaryRow
