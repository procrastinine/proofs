import Kpz.ThermalCurrent.VertexLaurentNetwork

/-!
# A train of interchanges in a common register

There are two useful orderings. For a register approaching from the
right, the crossings are multiplied in the written order. For an
incoming register on the left we use the reverse order.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]

namespace Network

variable (W : Network T)


def incoming (A : List (Slot T α)) (j : Slot T α) : Mat α :=
  (A.map fun i => W.link i j).prod

def outgoing (i : Slot T α) (A : List (Slot T α)) : Mat α :=
  (A.reverse.map fun j => W.link i j).prod

def future (t : ℕ) (A : List (Slot T α)) : PairM α (T.Carrier t) :=
  (A.map (W.wire t)).prod

def rows (m : ℕ) (A : List (Slot T α)) : PairM α (Cfg d m) :=
  (A.map (W.sweep m)).prod

lemma incoming_append : W.incoming (A++B) j = W.incoming A j * W.incoming B j := by
  rw [incoming,List.map_append,List.prod_append]
  rfl

lemma outgoing_append : W.outgoing i (A++B) = W.outgoing i B * W.outgoing i A := by
  rw [outgoing,List.reverse_append,List.map_append,List.prod_append]
  rfl

lemma future_append (t : ℕ) : W.future t (A++B) = W.future t A * W.future t B := by
  rw [future,List.map_append,List.prod_append]
  rfl

lemma rows_append (m : ℕ) : W.rows m (A++B) = W.rows m A * W.rows m B := by
  rw [rows,List.map_append,List.prod_append]
  rfl

lemma incoming_unit (hi : ∀ j ∈ A, i.Apart j) : IsUnitary (W.incoming A i) :=
  IsUnitary.prod A _ (fun j hj => W.link_unit (hi j hj).symm)

lemma outgoing_unit (hi : ∀ j ∈ A, i.Apart j) : IsUnitary (W.outgoing i A) :=
  IsUnitary.prod A.reverse _ (fun j hj => W.link_unit (hi j (List.mem_reverse.mp hj)))

lemma future_unit (t : ℕ) (A : List (Slot T α)) : IsUnitary (W.future t A) :=
  IsUnitary.prod A _ (fun i _ => W.wire_unit t i)

lemma rows_unit (m : ℕ) (A : List (Slot T α)) : IsUnitary (W.rows m A) :=
  IsUnitary.prod A _ (fun i _ => W.sweep_unit m i)

lemma incoming_map (f : Emb α β) (A : List (Slot T α)) (j : Slot T α) :
    f (W.incoming A j) = W.incoming (A.map (Slot.map f)) (j.map f) := by
  simp only [incoming,map_list_prod,List.map_map,Function.comp_def,link_map]

lemma outgoing_map (f : Emb α β) (i : Slot T α) (A : List (Slot T α)) :
    f (W.outgoing i A) = W.outgoing (i.map f) (A.map (Slot.map f)) := by
  simp only [outgoing,map_list_prod,← List.map_reverse,List.map_map,Function.comp_def,link_map]

lemma future_map (f : Emb α β) (A : List (Slot T α)) (t : ℕ) :
    extendStar (T.Carrier t) f (W.future t A) = W.future t (A.map (Slot.map f)) := by
  simp only [future,map_list_prod,List.map_map,Function.comp_def,wire_map]

lemma rows_map (f : Emb α β) (A : List (Slot T α)) (m : ℕ) :
    extendStar (Cfg d m) f (W.rows m A) = W.rows m (A.map (Slot.map f)) := by
  simp only [rows,map_list_prod,List.map_map,Function.comp_def,sweep_map]

lemma future_slots (l : List ℕ) (t : ℕ) :
    W.future t (slots T l) = crossing T W.square W.u l t := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change W.future t ((slots T l).map (Slot.map (auxStar _ _)) ++
      [⟨s,siteStar _ _⟩] : List (Slot T (Carrier T l × T.Carrier s))) =
        join (crossing T W.square W.u l t) (single T W.square W.u s t)
    rw [future_append,← future_map,ih]
    simp only [future,List.map_singleton,List.prod_singleton]
    rfl

lemma rows_slots (l : List ℕ) (m : ℕ) :
    W.rows m (slots T l) =
      rowProduct T (fun s => ((T.register s).gate (W.u*s)).Ug (r:=m)) l := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change W.rows m ((slots T l).map (Slot.map (auxStar _ _)) ++
      [⟨s,siteStar _ _⟩] : List (Slot T (Carrier T l × T.Carrier s))) =
        join (rowProduct T (fun s => ((T.register s).gate (W.u*s)).Ug (r:=m)) l)
          (((T.register s).gate (W.u*s)).Ug (r:=m))
    rw [rows_append,← rows_map,ih]
    simp only [rows,List.map_singleton,List.prod_singleton]
    rfl

end Network
end Laurent
end Kpz.ThermalCurrent
