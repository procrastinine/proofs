import Kpz.ThermalCurrent.VertexShiftBond
import Kpz.ThermalRegister.CutFixed

/-!
# Recoupling a separated physical endpoint
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary


lemma extra_energy (η : Bond d) (b : Bool) (n : ℕ) :
    padL d 0 (n+2) (addStart b) (n+1) (η.HZ 0 (n+1)) +
      padL d 0 (n+2) (extraPosition b n) 2 η.h = η.HZ 0 (n+2) := by
  have e {m : ℕ} (i : Fin m) :
      η.bondF 0 (m+1) i.val = padL d 0 (m+1) i.val 2 η.h := by
    simpa only [zero_add] using Gate.bondF_eq_padL η 0 (L:=m+1) (o:=i.val) (by omega)
  rw [HZ_bonds,HZ_bonds,map_sum]
  have H (i : Fin n) :
      padL d 0 (n+2) (addStart b) (n+1) (padL d 0 (n+1) i.val 2 η.h) =
        padL d 0 (n+2) (addStart b+i.val) 2 η.h := pad_nested (oldFit _ _) (by omega) _
  simp only [e,H]
  cases b
  · rw [Fin.sum_univ_succ]
    simp only [extraPosition,addStart,Bool.false_eq_true,ite_false,Fin.val_zero,
      Fin.val_succ,add_comm 1]
    exact add_comm _ _
  · rw [Fin.sum_univ_castSucc]
    simp only [extraPosition,addStart,ite_true,Fin.val_last,Fin.val_castSucc,zero_add]

lemma addSite_free (η : Bond d) (b : Bool) (n : ℕ) :
    addSite b (n+1) (free η (Fin d × α) n + eA2 α (extraTerm η b n)) =
      free η α (n+1) := by
  have he : free η (Fin d × α) n = eB2 (Fin d) (free η α n) := (eB2_site _).symm
  rw [he,map_add,extraTerm,addSite_bond,addSite_old,free,pad_site,extraOp,
    StarAlgEquiv.apply_symm_apply,←map_add,extra_energy]
  rfl

lemma other_end (b : Bool) (n : ℕ) (Y : PairM α (Fin d)) :
    pad (n+2) (addStart b) (thA (endSite (!b) n) Y) =
      thA (endSite (!b) (n+1)) Y := by
  have he {l : ℕ} (i : Fin l) (a c : α) : block a c (thA i Y) = loc i (block a c Y) := rfl
  refine ext_blocks fun a c => ?_
  rw [block_pad,he,he,padL_loc (oldFit b (n+1)) 0 _ (endSite (!b) (n+1)) ?_]
  cases b <;> simp [addStart,endSite,Nat.add_comm]

end Auxiliary

namespace Train

variable {U : Train η R}

lemma FixedEnds.addSite_energy (h : U.FixedEnds) (b : Bool) (n : ℕ) :
    addSite b (n+1) (free η (Fin d × α) n + eA2 α (extraTerm η b n) +
      eB2 (Fin d) (U.C n (!b))) = free η α (n+1) + U.C (n+1) (!b) := by
  obtain ⟨Y,hY⟩ := h
  rw [map_add,addSite_free,addSite_old,hY,hY,other_end]

lemma FixedEnds.addSite_expect [Nonempty α] (h : U.FixedEnds)
    (b : Bool) (n : ℕ) (β : ℝ) (X : Joint α d (n+1)) :
    gibbs (free η (Fin d × α) n + eA2 α (extraTerm η b n) +
      eB2 (Fin d) (U.C n (!b))) β (eB2 (Fin d) X) =
    gibbs (free η α (n+1) + U.C (n+1) (!b)) β (pad (n+2) (addStart b) X) := by
  have e := gibbs_hom (addSite b (n+1)).toStarAlgHom.toAlgHom
    (free η (Fin d × α) n + eA2 α (extraTerm η b n) + eB2 (Fin d) (U.C n (!b)))
    (eB2 (Fin d) X) β
  rw [←h.addSite_energy b n,←addSite_old]
  exact e.symm

end Train
end Kpz.ThermalTransport
