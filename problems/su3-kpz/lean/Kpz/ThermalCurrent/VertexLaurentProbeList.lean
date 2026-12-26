import Kpz.ThermalCurrent.LadderRows
import Kpz.ThermalCurrent.VertexLaurentJetMap
import Kpz.ThermalCurrent.VertexLaurentInsert

/-!
# A common spectral shift of all the auxiliary rows

The same matrix interchanges the registers at every shift. This
permits differentiation before or after sorting the list.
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



namespace Dressing

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {R : Gate α d} {S : Gate β d} {K : ℝ → PairM α (Fin d)}
    {J : ℝ → PairM β (Fin d)} {c : Flows} [NeZero m]

end Dressing
namespace Network

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport
open scoped Matrix.Norms.Operator

variable (W : Network (T.rows Q))


def probeGate (s : ℕ) (z : ℝ) := (((T.rows Q).register s).gate (W.u*s-z)).R

def probeAt (i : Slot (T.rows Q) α) := lift i.put (W.probeGate i.level)

def probeList (A : List (Slot (T.rows Q) α)) (z : ℝ) := (A.map fun i => W.probeAt i z).prod

lemma probeGate_cross (s : ℕ) :
    Intertwines Q (((T.rows Q).register s).gate (W.u*s)) (W.probeGate s) :=
  (T.register s).intertwines _ _

lemma probeList_unit (A : List (Slot (T.rows Q) α)) (z : ℝ) : IsUnitary (W.probeList A z) :=
  IsUnitary.prod A _ fun i _ =>
    IsUnitary.map ((W.probeGate_cross i.level).unitary z) (extendStar _ i.put)

lemma probeList_append (A B : List (Slot (T.rows Q) α)) :
    W.probeList (A++B) = W.probeList A * W.probeList B := by
  funext z
  rw [probeList,List.map_append,List.prod_append]
  rfl

lemma probeList_cons (i : Slot (T.rows Q) α) (A : List (Slot (T.rows Q) α)) :
    W.probeList (i::A) = W.probeAt i * W.probeList A := by
  funext z
  rw [probeList,List.map_cons,List.prod_cons]
  rfl

lemma probeList_single (i : Slot (T.rows Q) α) : W.probeList [i] = W.probeAt i := by
  funext z
  rw [probeList,List.map_singleton,List.prod_singleton]

lemma probeList_smooth (A : List (Slot (T.rows Q) α)) : Smooth (W.probeList A) := by
  induction A with
  | nil => exact contDiff_const
  | cons i A h =>
    rw [probeList_cons]
    exact smooth_product (smooth_lift _ (W.probeGate_cross _).smooth) h

lemma probeList_map (f : Emb α β) (A : List (Slot (T.rows Q) α)) :
    lift f (W.probeList A) = W.probeList (A.map (Slot.map f)) := by
  funext z
  simp only [Dressing.lift,probeList,map_list_prod,List.map_map]
  rfl

lemma probeList_commutes {Z : Mat α} (z : ℝ) (hc : ∀ i ∈ A, i.Orthogonal Z) :
    Commute (W.probeList A z) (auxHom α _ Z) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact extendStar_commutes _ _ _ (hc i hi)

lemma probeAt_pass (hij : i.Apart j) (z : ℝ) :
    SemiconjBy (auxHom α _ (W.link i j)) (W.probeAt i z * W.probeAt j z)
      (W.probeAt j z * W.probeAt i z) := by
  have he := (single_gate (T.rows Q) W.u i.level j.level (-z)).ambient i.put j.put hij
  simp only [rung,←sub_eq_add_neg] at he
  exact he

lemma outgoing_probe (ha : Separated A) (hi : i.Away A) (z : ℝ) :
    SemiconjBy (auxHom α _ (W.outgoing i A)) (W.probeList (i::A) z)
      (W.probeList (A++[i]) z) := by
  induction A with
  | nil =>
    rw [show W.outgoing i [] = 1 from rfl,map_one]
    exact Commute.one_left _
  | cons j A ih =>
    obtain ⟨hj,hA⟩ := List.pairwise_cons.mp ha
    have hij := hi j (by simp)
    have hk : i.Away A := fun a he => hi a (List.mem_cons_of_mem _ he)
    have he := W.probeList_commutes (A:=A) (Z:=W.link i j) z
      (fun a he => W.link_comm (hk a he).symm (hj a he).symm)
    have hg : Commute (W.probeAt j z) (auxHom α _ (W.outgoing i A)) :=
      extendStar_commutes _ _ _ (W.outgoing_commute hj hij.symm)
    have h₁ := (W.probeAt_pass hij z).mul_right he.symm
    have h₂ := SemiconjBy.mul_right hg.symm (ih hA hk)
    simp only [probeList_cons,probeList_append,Pi.mul_apply,mul_assoc] at h₁ h₂
    have ht : W.outgoing i (j::A) = W.outgoing i A * W.link i j := by
      simp only [outgoing,List.reverse_cons,List.map_append,List.prod_append,
        List.map_singleton,List.prod_singleton]
    simp only [probeList_cons,probeList_append,Pi.mul_apply,
      ht,map_mul,mul_assoc]
    exact h₂.mul_left h₁

end Network
end Laurent
end Kpz.ThermalCurrent
