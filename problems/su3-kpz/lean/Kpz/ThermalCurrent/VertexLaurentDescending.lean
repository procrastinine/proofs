import Kpz.ThermalCurrent.VertexLaurentBlockSwap
import Kpz.ThermalCurrent.VertexLaurentAscending

/-!
# The same tracial mean in either order of scales

The descending expression uses only the active copies, placed first on
the right and then brought to the left through the old slots.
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


variable {Y : PairM α (Cfg d m)}

def descTerm (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) (n : ℕ) :=
  turnBy (W.descFactor m A (B.drop (B.length-n)))ᴴ Y

def desc (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) :=
  avg B.length (W.descTerm A B Y)

lemma descFactor_map (f : Emb α β) (A B : List (Slot T α)) (m : ℕ) :
    extendStar (Cfg d m) f (W.descFactor m A B) =
      W.descFactor m (A.map (Slot.map f)) (B.map (Slot.map f)) := by
  simp only [descFactor,entry,map_list_prod,List.map_map,Function.comp_def,
    map_mul,extendStar_aux,outgoing_map,sweep_map]

lemma desc_map (f : Emb α β) (A B : List (Slot T α)) (Y : PairM α (Cfg d m)) :
    extendStar _ f (W.desc A B Y) =
      W.desc (A.map (Slot.map f)) (B.map (Slot.map f)) (extendStar _ f Y) := by
  simp only [desc,descTerm,avg,map_sum,map_smul,turn_map,star_adj,descFactor_map,
    List.map_drop,List.length_map]

lemma swap_terms (hs : Separated (B++A++D))
    (hl : ∀ i ∈ B, Higher A i.level) (hu : ∀ j ∈ D, Lower A j.level)
    (hy : Supported A Y) (x y : ℕ) :
    W.descTerm (A++D) B (W.term A D Y y) x =
      W.term (B++A) D (W.descTerm A B Y x) y := by
  let P := B.take (B.length-x)
  let S := B.drop (B.length-x)
  let J := D.take (D.length-y)
  let K := D.drop (D.length-y)
  have hB : P++S = B := List.take_append_drop _ _
  have hD : J++K = D := List.take_append_drop _ _
  have he : Separated (P++S++(A++J++K)) := by
    rw [hB,List.append_assoc A,hD,←List.append_assoc B]
    exact hs
  have hh := W.block_swap he
    (fun i hi => hl i (List.mem_of_mem_drop hi))
    (fun j hj => hu j (List.mem_of_mem_take hj)) hy
  rw [hB,List.append_assoc A,hD] at hh
  exact hh

lemma turn_avg (U : Mat α) (K : ℕ) (Z : ℕ → Mat α) :
    turnBy U (avg K Z) = avg K (fun i => turnBy U (Z i)) := by
  simp only [turnBy,avg,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]

lemma exchange (hs : Separated (B++A++D))
    (hl : ∀ i ∈ B, Higher A i.level) (hu : ∀ j ∈ D, Lower A j.level)
    (hy : Supported A Y) :
    W.desc (A++D) B (W.asc A D Y) = W.asc (B++A) D (W.desc A B Y) := by
  have he (i j : ℕ) := W.swap_terms hs hl hu hy i j
  simp only [term,descTerm] at he
  unfold asc desc term descTerm
  simp only [turn_avg,he]
  simp only [avg,←Finset.smul_sum]
  rw [smul_comm,sum_comm]

end Network
end Laurent
end Kpz.ThermalCurrent
