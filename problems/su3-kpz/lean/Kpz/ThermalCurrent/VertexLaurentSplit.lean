import Kpz.ThermalCurrent.VertexLaurentColumns

/-!
# The active and passive copies of one level occupy independent slots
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


lemma split_columns (h : Separated B) (ht : AtLevel B s)
    (hn : n ≤ B.length) :
    ∃ (f : Emb (Regs ((T.rows Q).Carrier s) n) α)
      (g : Emb (Regs ((T.rows Q).Carrier s) (B.length-n)) α),
      (∀ X Y, Commute (f X) (g Y)) ∧
      B.drop (B.length-n) = (columns (T.rows Q) s n).map (Slot.map f) ∧
      B.take (B.length-n) = (columns (T.rows Q) s (B.length-n)).map (Slot.map g) := by
  have hs : Separated (B.take (B.length-n) ++ B.drop (B.length-n)) := by
    rw [List.take_append_drop]
    exact h
  obtain ⟨hp,ha,hm⟩ := separated_iff.mp hs
  obtain ⟨f,hf,he⟩ := realize_level ha (s:=s) (n:=n)
    (fun i hi => ht i (List.mem_of_mem_drop hi)) (by rw [List.length_drop]; omega)
  obtain ⟨g,hg,hh⟩ := realize_level hp (s:=s) (n:=B.length-n)
    (fun i hi => ht i (List.mem_of_mem_take hi)) (by rw [List.length_take]; omega)
  refine ⟨f,g,fun X Y => he _ (fun i hi Z => ?_) X,hf,hg⟩
  exact (hh _ (fun j hj U => hm j hj i hi U Z) Y).symm

lemma comm_site_aux (α : Type) [Fintype α] [DecidableEq α] (f : Emb β γ) :
    ∀ X Y, Commute (((siteStar α γ).comp f) X) ((auxStar α γ) Y) :=
  fun X Y => (Mixed.comm_pair Y (f X)).symm

def linkOld (α : Type) [Fintype α] [DecidableEq α] (f : Emb β γ) : Emb (β × α) (α × γ) :=
  productStar ((siteStar α γ).comp f) (auxStar α γ) (comm_site_aux α f)

lemma product_commute_site {f : Emb β γ} {g : Emb δ γ}
    (h : ∀ X Y, Commute (f X) (g Y)) :
    ∀ X Y, Commute (linkOld α f X) (((siteStar α γ).comp g) Y) := by
  intro X Y
  refine product_commute ((siteStar α γ).comp f) (auxStar α γ) (comm_site_aux α f)
    (Y:=((siteStar α γ).comp g) Y) ?_ ?_ X
  · exact fun Z => (h Z Y).map (siteStar α γ)
  exact fun Z => Mixed.comm_pair Z (g Y)

lemma slot_append {P : List (Slot (T.rows Q) β)} (f : Emb β γ) (j : Emb α γ)
    (hc : ∀ X Y, Commute (f X) (j Y)) :
    (P.map (Slot.map (auxStar β α)) ++ A.map (Slot.map (siteStar β α))).map
      (Slot.map (productStar f j hc)) =
    P.map (Slot.map f) ++ A.map (Slot.map j) := by
  rw [List.map_append,List.map_map,List.map_map]
  have hs : (productStar f j hc).comp (siteStar _ _) = j :=
    StarAlgHom.ext (productStar_site f j hc)
  have hA : Slot.map (T:=T.rows Q) (productStar f j hc) ∘ Slot.map (siteStar _ _) = Slot.map j := by
    funext i
    rw [Function.comp_apply,Slot.map_map,hs]
  have hP : Slot.map (T:=T.rows Q) (productStar f j hc) ∘ Slot.map (auxStar _ _) = Slot.map f :=
    funext (Slot.join_aux f j hc)
  rw [hP,hA]

lemma separated_reverse_pair {P : List (Slot (T.rows Q) β)} (ha : Separated A) (hp : Separated P) :
    Separated (P.map (Slot.map (auxStar β α)) ++ A.map (Slot.map (siteStar β α))) := by
  refine separated_iff.mpr ⟨hp.map _, ha.map _,?_⟩
  intro i hi j hj
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hj
  exact fun X Y => Mixed.comm_pair _ _

end Network
end Laurent
end Kpz.ThermalCurrent
