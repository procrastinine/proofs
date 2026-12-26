import Kpz.ThermalCurrent.VertexLaurentResort
import Kpz.ThermalRegister.CutFixed

/-!
# Coherent entrance data for a thermal cut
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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


structure Coherent (W : Network (T.rows Q)) (A : List (Slot (T.rows Q) α)) (c : Flows)
    (U : Train η R) : Prop where
  width_le : width c ≤ m
  split : Separated A
  fixed : U.FixedEnds
  gate : R.R = (W.blockGate A m).R
  left : ∀ n, U.C n false = thA (endSite false n) (W.edge A m c)

lemma Coherent.empty (W : Network (T.rows Q)) (η : Bond (d^m)) (hw : width c ≤ m) :
    W.Coherent [] c (Train.unit η) where
  width_le := hw
  split := List.Pairwise.nil
  fixed := Train.fixed_unit _
  gate := by rw [blockGate_empty]; rfl
  left n := by rw [W.edge_empty hw,map_zero]; rfl

lemma Coherent.lift (h : W.Coherent A c U) (f : Emb α β) :
    W.Coherent (A.map (Slot.map f)) c (U.lift f) where
  width_le := h.width_le
  split := h.split.map f
  fixed := h.fixed.lift f
  gate := by
    change extendStar _ f R.R = _
    rw [h.gate,blockGate_map]
  left n := by
    change extendStar _ f (U.C n false) = _
    rw [h.left,←W.edge_map f A h.width_le]
    exact Profile.Cut.extend_thA f.toAlgHom _ _

lemma Coherent.resort (h : W.Coherent (A++B) c U) (hs : Separated (B++A)) :
    W.Coherent (B++A) c (U.lift (W.resort hs)) where
  width_le := h.width_le
  split := hs
  fixed := h.fixed.lift _
  gate := by
    change extendStar _ (W.resort hs) R.R = _
    rw [h.gate,resort_gate]
  left n := by
    change extendStar _ (W.resort hs) (U.C n false) = _
    rw [h.left,←W.resort_edge hs h.width_le]
    exact Profile.Cut.extend_thA (W.resort hs).toAlgHom _ _

lemma gA_extend (X : PairM α (Fin d)) :
    gA β X = extendStar _ (auxStar α β) X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
  rw [gA_apply]
  change _ = auxHom α β (blkM X x y) (a,b) (a',b')
  rw [auxHom_apply,kronecker_apply,Matrix.one_apply]
  rfl

lemma gB_extend (X : PairM β (Fin d)) :
    gB α X = extendStar _ (siteStar α β) X := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨a',b'⟩,y⟩
  rw [gB_apply]
  change _ = siteHom α β (blkM X x y) (a,b) (a',b')
  rw [siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  rfl

variable [Nonempty α] [Nonempty β] {P : List (Slot (T.rows Q) β)}

lemma Coherent.combine (h : W.Coherent A c U) (g : W.Coherent P c U₁) :
    W.Coherent (P.map (Slot.map (siteStar α β)) ++ A.map (Slot.map (auxStar α β))) c
      (U.combine U₁) := by
  have hs : Separated (P.map (Slot.map (siteStar α β)) ++ A.map (Slot.map (auxStar α β))) := by
    refine List.pairwise_append.mpr ⟨g.split.map _,h.split.map _,?_⟩
    intro i hi j hj
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
    exact fun X Y => (Mixed.comm_pair _ _).symm
  refine ⟨h.width_le,hs,h.fixed.combine g.fixed,?_,?_⟩
  · rw [Gate.stack_R,gA_extend,gB_extend,g.gate,h.gate,blockGate_append,
      blockGate_map,blockGate_map]
  intro n
  rw [W.edge_append hs h.width_le,←W.edge_map _ _ h.width_le,
    ←W.edge_map _ _ h.width_le,←W.blockGate_map,←h.gate,
    ←gA_extend,←gA_extend,←gB_extend]
  simp only [Train.combine,Bool.false_eq_true,ite_false,h.left,g.left,turnBy,
    conjTranspose_conjTranspose,Gate.Rg,map_add,map_mul,thA_conjTranspose,thA_gA,thA_gB]

lemma Coherent.concat [Nonempty γ] (h : W.Coherent A c U) (g : W.Coherent P c U₁)
    (f : Emb α γ) (j : Emb β γ) (hc : ∀ X Y, Commute (f X) (j Y)) :
    W.Coherent (P.map (Slot.map j) ++ A.map (Slot.map f)) c
      ((U.combine U₁).lift (productStar f j hc)) := by
  have he := (h.combine g).lift (productStar f j hc)
  rw [List.map_append,List.map_map,List.map_map] at he
  have hs : (productStar f j hc).comp (siteStar _ _) = j :=
    StarAlgHom.ext (productStar_site f j hc)
  have hA : Slot.map (T:=T.rows Q) (productStar f j hc) ∘ Slot.map (auxStar _ _) = Slot.map f :=
    funext (Slot.join_aux f j hc)
  have hP : Slot.map (T:=T.rows Q) (productStar f j hc) ∘ Slot.map (siteStar _ _) = Slot.map j := by
    funext i
    rw [Function.comp_apply,Slot.map_map,hs]
  rw [hA,hP] at he
  exact he

lemma Coherent.unique {S' : Gate α (d^m)} {V' : Train η S'} (h : W.Coherent A c U)
    (g : W.Coherent A c V') : R = S' ∧ ∀ n k, U.cut n k = V'.cut n k := by
  have he : R = S' := by
    have hr := h.gate.trans g.gate.symm
    cases R
    cases S'
    congr
  subst S'
  exact ⟨rfl,fun n k => by rw [Train.cut,Train.cut,h.left,g.left]⟩

end Network
end Laurent
end Kpz.ThermalCurrent
