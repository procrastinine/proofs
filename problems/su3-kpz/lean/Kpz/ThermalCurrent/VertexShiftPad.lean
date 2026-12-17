import Kpz.ThermalRegister.CutSplitIndex

/-!
# A missing boundary site as an extra finite register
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


/-- When a site is added on the right the old interval starts at zero.
When it is added on the left the old interval starts at one. -/
def addStart (b : Bool) : ℕ := if b then 0 else 1

def detach (d n : ℕ) (b : Bool) : Cfg d (n+1) ≃ Cfg d 1 × Cfg d n :=
  if b then (cfgSplit d (show n+1 = n+1 from rfl)).trans (Equiv.prodComm _ _)
  else cfgSplit d (Nat.add_comm _ _)

lemma reattach_site (b : Bool) (X : Obs d n) :
    padL d 0 (n+1) (addStart b) n X =
      (siteHom (Cfg d 1) _ X).submatrix (detach d n b) (detach d n b) := by
  cases b
  · exact pad_cfg_right (Nat.add_comm n 1) X
  rw [addStart,ite_eq_left rfl,pad_cfg_left (show n+1 = n+1 from rfl)]
  ext x y
  simp only [detach,ite_true,submatrix_apply,Equiv.trans_apply,Equiv.prodComm_apply,
    siteHom_apply,auxHom_apply,kroneckerMap_apply,mul_comm]
  rfl

lemma reattach_extra (b : Bool) (X : One d) :
    loc (endSite b n) X =
      (auxHom _ (Cfg d n) (loc (0:Fin 1) X)).submatrix (detach d n b) (detach d n b) := by
  cases b
  · rw [←padL_loc (show 0+1 ≤ n+1 from by omega) 0 (0:Fin 1) (endSite false n) rfl]
    exact pad_cfg_left (Nat.add_comm n 1) _
  rw [←padL_loc (show n+1 ≤ n+1 from le_rfl) 0 (0:Fin 1) (endSite true n) rfl,
    pad_cfg_right (show n+1 = n+1 from rfl)]
  ext x y
  simp only [detach,ite_true,submatrix_apply,Equiv.trans_apply,Equiv.prodComm_apply,
    siteHom_apply,auxHom_apply,kroneckerMap_apply,mul_comm]
  rfl

def extraIndex (α : Type) (d n : ℕ) (b : Bool) :
    α × Cfg d (n+1) ≃ (Fin d × α) × Cfg d n :=
  (Equiv.prodCongr (Equiv.refl α)
    ((detach d n b).trans (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin d)) (Equiv.refl _)))).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)))

def addSite (b : Bool) (n : ℕ) :
    Joint (Fin d × α) d n ≃⋆ₐ[ℂ] Joint α d (n+1) :=
  reindexStarAlgEquiv ℂ ℂ (extraIndex α d n b).symm

lemma addSite_entry (b : Bool) (X : Joint (Fin d × α) d n) (i j : α)
    (x y : Cfg d (n+1)) :
    addSite b n X (i,x) (j,y) =
      X (((detach d n b x).1 0,i),(detach d n b x).2)
        (((detach d n b y).1 0,j),(detach d n b y).2) := rfl

lemma addSite_old (b : Bool) (X : Joint α d n) :
    addSite b n (eB2 (Fin d) X) = pad (n+1) (addStart b) X := by
  refine ext_blocks fun i j => ?_
  rw [block_pad,reattach_site]
  ext x y
  rw [block_apply,addSite_entry,eB2_apply,submatrix_apply,siteHom_apply,kronecker_apply,
    Matrix.one_apply,block_apply,mul_comm]
  have he (a b : Cfg d 1) : a 0 = b 0 ↔ a=b :=
    ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0]; exact h,by rintro rfl; rfl⟩
  simp only [he]

lemma addSite_extra (b : Bool) (X : One d) :
    addSite (α:=α) b n (eA2 α (auxHom _ _ X)) =
      siteHom α _ (loc (endSite b n) X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  have he (x y : Cfg d 1) : loc (0:Fin 1) X x y = X (x 0) (y 0) := by
    rw [loc_apply,ite_eq_left]
    funext k
    rw [Subsingleton.elim k 0,Function.update_self]
  rw [addSite_entry,eA2_apply,auxHom_apply,kronecker_apply,siteHom_apply,kronecker_apply,
    reattach_extra,submatrix_apply,auxHom_apply,kronecker_apply,he,Matrix.one_apply]
  rw [mul_comm _ (if i=j then (1:ℂ) else 0),Matrix.one_apply]

end Auxiliary
end Kpz.ThermalTransport
