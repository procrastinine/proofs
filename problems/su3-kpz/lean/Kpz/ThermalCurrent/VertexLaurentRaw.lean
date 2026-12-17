import Kpz.ThermalCurrent.VertexLaurentDescending

/-!
# A finite list of ordered levels

The registers are written in increasing order. The physical
construction adjoins the largest level first. The tracial estimate
can instead adjoin it last.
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


def Below (A B : List (Slot T α)) := ∀ i ∈ A, ∀ j ∈ B, i.level < j.level

def Ordered (L : List (List (Slot T α))) := L.Pairwise Below

variable {L : List (List (Slot T α))}

lemma ordered_cons : Ordered (B::L) ↔ Below B L.flatten ∧ Ordered L := by
  rw [Ordered,List.pairwise_cons]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i hi j hj
    obtain ⟨A,hA,hj⟩ := List.mem_flatten.mp hj
    exact h A hA i hi j hj
  · exact fun h A hA i hi j hj => h i hi j (List.mem_flatten.mpr ⟨A,hA,hj⟩)

lemma ordered_last : Ordered (L++[B]) ↔ Ordered L ∧ Below L.flatten B := by
  rw [Ordered,List.pairwise_append]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h i hi j hj
    obtain ⟨A,hA,hi⟩ := List.mem_flatten.mp hi
    exact h.2 A hA B (by simp) i hi j hj
  · refine fun h => ⟨List.pairwise_singleton _ _,?_⟩
    intro A hA b hb i hi j hj
    obtain rfl := List.mem_singleton.mp hb
    exact h i (List.mem_flatten.mpr ⟨A,hA,hi⟩) j hj

namespace Network

variable (W : Network T)

def raw (W : Network T) (X : Mat (Cfg d m)) : List (List (Slot T α)) → PairM α (Cfg d m)
  | [] => siteHom α _ X
  | B::L => W.desc L.flatten B (W.raw X L)

lemma raw_map (f : Emb α β) (X : Mat (Cfg d m)) (L : List (List (Slot T α))) :
    extendStar _ f (W.raw X L) = W.raw X (L.map (List.map (Slot.map f))) := by
  induction L with
  | nil => exact extendStar_site _ _
  | cons B L ih =>
    rw [raw,desc_map,ih,List.map_cons,raw,List.map_flatten]

lemma raw_supported (X : Mat (Cfg d m)) (L : List (List (Slot T α))) :
    Supported L.flatten (W.raw X L) := by
  induction L with
  | nil => exact fun f _ _ => ⟨_,extendStar_site f X⟩
  | cons B L ih =>
    intro β _ _ f D hd
    rw [List.flatten_cons] at hd
    obtain ⟨B',L',_,hb,hl⟩ := List.map_eq_append_iff.mp hd.symm
    obtain ⟨Z,hZ⟩ := ih f L' hl.symm
    exact ⟨W.desc L' B' Z,by rw [desc_map,hZ,hb,hl,raw]⟩

lemma desc_empty (B : List (Slot T α)) (X : PairM α (Cfg d m)) :
    W.desc [] B X = W.asc [] B X := by
  rw [desc,asc]
  congr 1
  funext n
  have hb (P : List (Slot T α)) : W.bridge [] P = 1 := by
    induction P with
    | nil => rfl
    | cons i P ih => rw [bridge_cons,ih,one_mul]; rfl
  simp [descTerm,term,descFactor,entry,outgoing,ascFactor,hb,rows]

lemma raw_last (X : Mat (Cfg d m)) (hs : Separated (L.flatten++B))
    (ho : Ordered L) (hb : Below L.flatten B) :
    W.raw X (L++[B]) = W.asc L.flatten B (W.raw X L) := by
  induction L with
  | nil => exact W.desc_empty B (siteHom α _ X)
  | cons A L ih =>
    rw [List.flatten_cons] at hs hb
    obtain ⟨hl,ho⟩ := ordered_cons.mp ho
    have hu : Below L.flatten B := fun i hi => hb i (List.mem_append_right _ hi)
    have hh : Separated (L.flatten++B) := by
      rw [List.append_assoc] at hs
      exact (separated_iff.mp hs).2.1
    rw [List.cons_append,raw,ih hh ho hu,List.flatten_append,List.flatten_singleton,
      raw,List.flatten_cons]
    exact W.exchange hs hl (fun j hj i hi => hu i hi j hj) (W.raw_supported _ _)

end Network
end Laurent
end Kpz.ThermalCurrent
