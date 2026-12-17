import Kpz.YangianEnergy.Transfer
import Kpz.YangianEnergy.Range

/-!
# Changing the starting site of a periodic row

The auxiliary partial trace is cyclic across a site which is disjoint
from all other physical factors. This applies to inhomogeneous rows,
in particular to a row with one derivative inserted.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian.Periodic

variable {d L : ℕ} {α : Type} [Fintype α] [DecidableEq α]

lemma monodromy_congr {W Z : Fin L → PairM α (Fin d)} {l : List (Fin L)}
    (h : ∀ i ∈ l, W i = Z i) : monodromy W l = monodromy Z l := by
  unfold monodromy
  exact congrArg List.prod (List.map_congr_left fun i hi => congrArg (thA i) (h i hi))

lemma monodromy_commute (W : Fin L → PairM α (Fin d)) {l : List (Fin L)} {X : ChainOp d L}
    (hc : ∀ i ∈ l, ∀ A, Commute X (loc i A)) :
    Commute (siteHom α (Cfg d L) X) (monodromy W l) := by
  refine Commute.list_prod_right _ _ fun M hM => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
  exact commute_siteHom_thA (fun a b => (hc i hi _).eq) _

lemma monodromy_disjoint (W : Fin L → PairM α (Fin d)) {l : List (Fin L)}
    {i : Fin L} (hi : i ∉ l) (A : One d) :
    Commute (siteHom α (Cfg d L) (loc i A)) (monodromy W l) :=
  monodromy_commute W fun j hj B => loc_comm (show i ≠ j by intro e; subst j; exact hi hj) A B

lemma ptr_turn {i : Fin L} {M : PairM α (Cfg d L)}
    (h : ∀ A, Commute (siteHom α (Cfg d L) (loc i A)) M) (R : PairM α (Fin d)) :
    ptrA (thA i R * M) = ptrA (M * thA i R) := by
  refine kron_induction (α := α) (β := Fin d) (thA i) (fun X : PairM α (Cfg d L) => ptrA (X * M) = ptrA (M * X)) ?_ ?_ ?_ ?_ R
  · rw [zero_mul, mul_zero]
  · intro X Y hx hy
    rw [add_mul, mul_add, Kpz.Rows.ptrA_add, Kpz.Rows.ptrA_add, hx, hy]
  · intro c X hx
    rw [smul_mul_assoc, mul_smul_comm, Kpz.Rows.ptrA_smul, Kpz.Rows.ptrA_smul, hx]
  · intro A B
    rw [thA_aux, thA_site, mul_assoc, (h B).eq, ptrA_aux_mul, mul_assoc,
      ← aux_site_comm]

variable [NeZero L]

/-- Sites i through i+n−1 in product order. -/
def segment (i : Fin L) (n : ℕ) : List (Fin L) :=
  (List.ofFn (fun j : Fin n => i + (j.val : Fin L))).reverse

lemma segment_zero (i : Fin L) : segment i 0 = [] := by simp [segment]

lemma segment_full : segment 0 L = lI L := by
  rw [segment, lI]
  simp only [zero_add, Fin.cast_val_eq_self]
  rfl

lemma segment_start (i : Fin L) (n : ℕ) :
    segment i (n+1) = segment (i+1) n ++ [i] := by
  symm
  rw [segment, segment, List.ofFn_succ, List.reverse_cons]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    add_assoc, add_comm (1 : Fin L)]

lemma segment_end (i : Fin L) (n : ℕ) :
    segment i (n+1) = (i + (n : Fin L)) :: segment i n := by
  rw [segment, segment, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp only [Fin.val_castSucc, Fin.val_last, List.reverse_singleton, List.singleton_append]

lemma segment_split (i : Fin L) (m n : ℕ) :
    segment i (m+n) = segment (i + (m : Fin L)) n ++ segment i m := by
  rw [segment, List.ofFn_add, List.reverse_append, segment, segment]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.cast_add, add_assoc]

lemma mem_segment {i j : Fin L} {n : ℕ} :
    j ∈ segment i n ↔ ∃ k : Fin n, i + (k.val : Fin L) = j := by
  rw [segment, List.mem_reverse, List.mem_ofFn]

lemma segment_nodup (i : Fin L) {n : ℕ} (h : n ≤ L) : (segment i n).Nodup := by
  rw [segment, List.nodup_reverse, List.nodup_ofFn]
  intro a b he
  have hh := congrArg Fin.val (add_left_cancel he)
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hh
  exact Fin.ext hh

lemma first_fresh (i : Fin L) {n : ℕ} (h : n < L) : i ∉ segment (i+1) n := by
  have he := segment_nodup i (show n+1 ≤ L by omega)
  rw [segment_start, List.nodup_append] at he
  exact fun hi => he.2.2 i hi i (by simp) rfl

lemma last_fresh (i : Fin L) {n : ℕ} (h : n < L) :
    i + (n : Fin L) ∉ segment i n := by
  have he := segment_nodup i (show n+1 ≤ L by omega)
  rw [segment_end, List.nodup_cons] at he
  exact he.1

lemma next_cycle (i : Fin L) :
    (i+1) + ((L-1 : ℕ) : Fin L) = i := by
  rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (NeZero.pos L),
    Fin.natCast_self, add_zero]

lemma trace_turn (W : Fin L → PairM α (Fin d)) (i : Fin L) :
    ptrA (monodromy W (segment i L)) = ptrA (monodromy W (segment (i+1) L)) := by
  have he : L - 1 + 1 = L := Nat.sub_add_cancel (NeZero.pos L)
  have h₁ := segment_start i (L-1)
  have h₂ := segment_end (i+1) (L-1)
  rw [he] at h₁ h₂
  rw [h₁, h₂, next_cycle, monodromy_cons, monodromy_append, monodromy_cons,
    show monodromy W [] = 1 by simp [monodromy], mul_one]
  exact (ptr_turn (monodromy_disjoint W (first_fresh i (Nat.sub_lt (NeZero.pos L)
    (by decide)))) _).symm

theorem trace_segment (W : Fin L → PairM α (Fin d)) (i : Fin L) :
    ptrA (monodromy W (segment i L)) = ptrA (monodromy W (lI L)) := by
  have h (n : ℕ) : ptrA (monodromy W (segment (n : Fin L) L)) =
      ptrA (monodromy W (segment 0 L)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← trace_turn]
      exact ih
  simpa only [Fin.cast_val_eq_self, segment_full] using h i.val

end Kpz.Yangian.Periodic
