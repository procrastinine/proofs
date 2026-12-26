import Kpz.ThermalCurrent.VertexLaurentBoundary

/-!
# The gate and entrance Hamiltonian of an ordered list of rows
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable (W : Network (T.rows Q))

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {c : Flows} [NeZero m]


def blockGate (A : List (Slot (T.rows Q) α)) (m : ℕ) : Gate α (d^m) where
  R := encodeRegister α d m (W.rows m A)
  unit_left := by rw [← encodeRegister_star,← map_mul,(W.rows_unit m A).left,map_one]
  unit_right := by rw [← encodeRegister_star,← map_mul,(W.rows_unit m A).right,map_one]

lemma blockGate_append (m : ℕ) :
    (W.blockGate (A++B) m).R = (W.blockGate A m).R * (W.blockGate B m).R := by
  simp only [blockGate,rows_append,map_mul]

lemma blockGate_map (f : Emb α β) (A : List (Slot (T.rows Q) α)) (m : ℕ) :
    extendStar _ f (W.blockGate A m).R = (W.blockGate (A.map (Slot.map f)) m).R := by
  simp only [blockGate,encode_extend,rows_map]

lemma blockGate_single (i : Slot (T.rows Q) α) (m : ℕ) :
    (W.blockGate [i] m).R = extendStar _ i.put
      (cellGate (((T.rows Q).register i.level).gate (W.u * i.level)) m).R := by
  simp only [blockGate,rows,List.map_singleton,List.prod_singleton,sweep,cellGate,encode_extend]

lemma blockGate_empty (m : ℕ) : (W.blockGate (α:=α) [] m).R = 1 := by
  simp only [blockGate,rows,List.map_nil,List.prod_nil,map_one]

def edge (A : List (Slot (T.rows Q) α)) (m : ℕ) [NeZero m] (c : Flows) :=
  start Q (W.probeList A) m c

lemma edge_map (f : Emb α β) (A : List (Slot (T.rows Q) α)) (hw : width c ≤ m) :
    extendStar _ f (W.edge A m c) = W.edge (A.map (Slot.map f)) m c := by
  rw [edge,edge,←probeList_map, start_map Q _ (W.probeList_smooth _) hw]

lemma edge_single (i : Slot (T.rows Q) α) (hw : width c ≤ m) :
    W.edge [i] m c = extendStar _ i.put (start Q (W.probeGate i.level) m c) := by
  rw [edge,probeList_single,probeAt,start_map Q _ (W.probeGate_cross _).smooth hw]

lemma edge_empty (hw : width c ≤ m) : W.edge (α:=α) [] m c = 0 :=
  start_unit Q hw

lemma edge_snoc (ha : Separated A) (hi : i.Away A) (hw : width c ≤ m) :
    W.edge (A ++ [i]) m c = W.edge [i] m c +
      turnBy (W.blockGate [i] m).Rᴴ (W.edge A m c) := by
  obtain ⟨l,f,hf,he⟩ := ha.realize
  have hc : ∀ X Y, Commute (f X) (i.put Y) :=
    fun X Y => he _ (fun j hj Z => (hi j hj Y Z).symm) X
  rw [edge,probeList_append,probeList_single,probeAt,W.edge_single i hw,
    blockGate_single,hf,←probeList_map,←edge_map W _ _ hw]
  exact start_product (W.probeList_smooth _) (fun z => (W.probeList_unit _ z).left)
    (W.probeGate_cross _) hc hw

lemma edge_append (ha : Separated (A++B)) (hw : width c ≤ m) :
    W.edge (A++B) m c = W.edge B m c +
      turnBy (W.blockGate B m).Rᴴ (W.edge A m c) := by
  induction B using List.reverseRecOn with
  | nil =>
    rw [List.append_nil,edge_empty W hw,blockGate_empty,turnBy,conjTranspose_one,
      conjTranspose_one,Matrix.one_mul,Matrix.mul_one,zero_add]
  | append_singleton B i ih =>
    rw [←List.append_assoc] at ha ⊢
    obtain ⟨hAB,_,h⟩ := List.pairwise_append.mp ha
    have hi : i.Away (A++B) := fun j hj => (h j hj i (List.mem_singleton_self _)).symm
    have hB := (List.pairwise_append.mp hAB).2.1
    have hi' : i.Away B := fun j hj => hi j (List.mem_append_right _ hj)
    rw [edge_snoc W hAB hi hw,ih hAB,edge_snoc W hB hi' hw,blockGate_append,
      conjTranspose_mul,turnBy_add,turnBy_comp,add_assoc]

end Network
end Laurent
end Kpz.ThermalCurrent
